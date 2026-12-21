import OeisProofs.A399658.Level1
import OeisProofs.A399658.Main
import Mathlib.NumberTheory.Multiplicity

/-!
# Alper Ferudun's conjecture `a n ≥ n² - 5 n` when `2 n - 1` is a power of `3`

For every `k`, at `n = (3 ^ k + 1) / 2` (that is, `2 n - 1 = 3 ^ k`) the return time satisfies
`a n ≥ n² - 5 n`.

Proof: the level-1 test `conj_of_level1`, through `good1_card_le_cover`.
* `2` is a primitive root modulo every power of `3`, so modulo `3 ^ k` the doubling orbit of a
  nonzero residue `r` is the set of all residues with the same `3`-adic valuation as `r`.
* `2 ^ t - 1` has `3`-adic valuation `v` for `t = 2 · 3 ^ (v - 1)` (`v ≥ 1`, lifting the
  exponent) and `0` for `t = 1`. With `2 ^ t ≤ n` this covers every valuation `v` with
  `3 ^ v ≤ log₂ n`.
* So only residues `r ≤ 2 n - 2` divisible by `3 ^ V`, `V = log₃ (log₂ n) + 1`, can be good at
  level 1. There are at most `(2 n - 2) / 3 ^ V` of them, and `3 ^ V > log₂ n`.
-/

namespace OeisA399658

/-! ## The multiplicative order of `2` modulo `3 ^ m` -/

theorem two_pow_mod_three_of_odd (e : ℕ) : 2 ^ (2 * e + 1) ≡ 2 [MOD 3] := by
  have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have e1 : (2 : ℕ) ^ (2 * e + 1) = 2 * 4 ^ e := by
    rw [pow_succ, pow_mul]; norm_num; ring
  rw [e1]
  calc 2 * 4 ^ e ≡ 2 * 1 ^ e [MOD 3] := (h4.pow e).mul_left 2
    _ = 2 := by simp

/-- Lifting the exponent: `v₃(4 ^ e - 1) = 1 + v₃(e)` for `e ≠ 0`. -/
theorem padicValNat_four_pow_sub_one (e : ℕ) (he : e ≠ 0) :
    padicValNat 3 (4 ^ e - 1) = 1 + padicValNat 3 e := by
  have h := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1) (by decide) (by norm_num)
    (by norm_num) (by norm_num) he
  rw [one_pow] at h
  rw [h]
  norm_num

/-- If `2 ^ d ≡ 1 (mod 3 ^ m)` with `m ≥ 1`, then `2 · 3 ^ (m - 1) ∣ d`. -/
theorem ord_dvd_of_two_pow_modEq_one (m d : ℕ) (hm : 1 ≤ m) (h : 2 ^ d ≡ 1 [MOD 3 ^ m]) :
    2 * 3 ^ (m - 1) ∣ d := by
  have h3 : 2 ^ d ≡ 1 [MOD 3] := Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) h
  obtain ⟨e, rfl | rfl⟩ := Nat.even_or_odd' d
  · rcases Nat.eq_zero_or_pos e with he | he
    · subst he; simp
    have hd : 3 ^ m ∣ 4 ^ e - 1 := by
      have h' := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp h.symm
      have e4 : (2 : ℕ) ^ (2 * e) = 4 ^ e := by rw [pow_mul]; norm_num
      rwa [e4] at h'
    have h44 : 4 ≤ 4 ^ e := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ e := Nat.pow_le_pow_right (by norm_num) he
    have hne : 4 ^ e - 1 ≠ 0 := by omega
    have hle : m ≤ padicValNat 3 (4 ^ e - 1) := by
      rcases (padicValNat_dvd_iff m (4 ^ e - 1)).mp hd with h0 | h0
      · exact absurd h0 hne
      · exact h0
    rw [padicValNat_four_pow_sub_one e he.ne'] at hle
    have he3 : 3 ^ (m - 1) ∣ e := (padicValNat_dvd_iff (m - 1) e).mpr (Or.inr (by omega))
    exact Nat.mul_dvd_mul_left 2 he3
  · exfalso
    have h12 : 1 ≡ 2 [MOD 3] := h3.symm.trans (two_pow_mod_three_of_odd e)
    exact absurd h12 (by decide)

/-- `2` is a primitive root modulo every power of `3`. -/
theorem exists_two_pow_modEq (m u : ℕ) (hu : ¬ 3 ∣ u) : ∃ j, 2 ^ j ≡ u [MOD 3 ^ m] := by
  classical
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact ⟨0, Nat.modEq_one⟩
  have hpos : 0 < 3 ^ m := by positivity
  have hcop2 : Nat.Coprime (3 ^ m) 2 := Nat.Coprime.pow_left _ (by decide)
  set S := (Finset.range (2 * 3 ^ (m - 1))).image (fun j => 2 ^ j % 3 ^ m) with hS
  set T := (Finset.range (3 ^ m)).filter (Nat.Coprime (3 ^ m)) with hT
  have hTcard : T.card = 2 * 3 ^ (m - 1) := by
    have h1 : T.card = Nat.totient (3 ^ m) := by rw [Nat.totient_eq_card_coprime]
    rw [h1, Nat.totient_prime_pow Nat.prime_three hm]
    norm_num [mul_comm]
  have hST : S ⊆ T := by
    intro x hx
    rw [hS, Finset.mem_image] at hx
    obtain ⟨j, -, rfl⟩ := hx
    rw [hT, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hpos, ?_⟩
    have hc : Nat.Coprime (3 ^ m) (2 ^ j) := Nat.Coprime.pow_right _ hcop2
    unfold Nat.Coprime at hc ⊢
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact hc
  have key : ∀ i j : ℕ, i ≤ j → j < 2 * 3 ^ (m - 1) → 2 ^ i % 3 ^ m = 2 ^ j % 3 ^ m → i = j := by
    intro i j hij hj he
    have he' : 2 ^ i * 1 ≡ 2 ^ i * 2 ^ (j - i) [MOD 3 ^ m] := by
      rw [mul_one, ← pow_add, Nat.add_sub_cancel' hij]
      exact he
    have hc : Nat.gcd (3 ^ m) (2 ^ i) = 1 := Nat.Coprime.pow_right _ hcop2
    have h1 := Nat.ModEq.cancel_left_of_coprime hc he'
    have hdv := ord_dvd_of_two_pow_modEq_one m (j - i) hm h1.symm
    have : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdv (by omega)
    omega
  have hScard : S.card = 2 * 3 ^ (m - 1) := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases le_total i j with h | h
    · exact key i j h hj hij
    · exact (key j i h hi hij.symm).symm
  have hEq : S = T := Finset.eq_of_subset_of_card_le hST (by rw [hScard, hTcard])
  have hmem : u % 3 ^ m ∈ T := by
    rw [hT, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hpos, ?_⟩
    have hc : Nat.Coprime (3 ^ m) u :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hu)
    unfold Nat.Coprime at hc ⊢
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact hc
  rw [← hEq, hS, Finset.mem_image] at hmem
  obtain ⟨j, -, hj⟩ := hmem
  exact ⟨j, hj⟩

/-- Doubling acts transitively on residues mod `3 ^ k` of a given valuation `v ≤ k`. -/
theorem exists_orbit_pow_three (k v u w : ℕ) (hv : v ≤ k) (hu : ¬ 3 ∣ u) (hw : ¬ 3 ∣ w) :
    ∃ j, 3 ^ v * u ≡ 2 ^ j * (3 ^ v * w) [MOD 3 ^ k] := by
  obtain ⟨j1, h1⟩ := exists_two_pow_modEq (k - v) u hu
  obtain ⟨j2, h2⟩ := exists_two_pow_modEq (k - v) w hw
  have hφpos : 1 ≤ Nat.totient (3 ^ (k - v)) := Nat.totient_pos.mpr (by positivity)
  have hE : 2 ^ Nat.totient (3 ^ (k - v)) ≡ 1 [MOD 3 ^ (k - v)] :=
    Nat.ModEq.pow_totient (Nat.Coprime.pow_right _ (by decide))
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hφpos
  rw [hc] at hE
  refine ⟨j1 + c * j2, ?_⟩
  have e1 : 2 ^ (j1 + c * j2) * 2 ^ j2 = 2 ^ j1 * (2 ^ (1 + c)) ^ j2 := by
    rw [← pow_add, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hmain : u ≡ 2 ^ (j1 + c * j2) * w [MOD 3 ^ (k - v)] := by
    calc u ≡ 2 ^ j1 [MOD 3 ^ (k - v)] := h1.symm
      _ = 2 ^ j1 * 1 ^ j2 := by simp
      _ ≡ 2 ^ j1 * (2 ^ (1 + c)) ^ j2 [MOD 3 ^ (k - v)] := (hE.symm.pow j2).mul_left _
      _ = 2 ^ (j1 + c * j2) * 2 ^ j2 := e1.symm
      _ ≡ 2 ^ (j1 + c * j2) * w [MOD 3 ^ (k - v)] := h2.mul_left _
  have h3 := hmain.mul_left' (3 ^ v)
  rw [← pow_add, Nat.add_sub_cancel' hv] at h3
  calc 3 ^ v * u ≡ 3 ^ v * (2 ^ (j1 + c * j2) * w) [MOD 3 ^ k] := h3
    _ = 2 ^ (j1 + c * j2) * (3 ^ v * w) := by ring

/-! ## Valuations of `2 ^ t - 1` -/

theorem exists_pow_mul_of_padicValNat (x : ℕ) (hx : x ≠ 0) :
    ∃ w, ¬ 3 ∣ w ∧ x = 3 ^ padicValNat 3 x * w := by
  obtain ⟨w, hw⟩ := pow_padicValNat_dvd (p := 3) (n := x)
  refine ⟨w, fun h3 => ?_, hw⟩
  obtain ⟨c, rfl⟩ := h3
  have hd : 3 ^ (padicValNat 3 x + 1) ∣ x :=
    Dvd.intro c (by rw [pow_succ, mul_assoc]; exact hw.symm)
  exact pow_succ_padicValNat_not_dvd hx hd

/-- For every `v` there is `t` with `1 ≤ t ≤ max 1 (3 ^ v)` and `v₃(2 ^ t - 1) = v`:
`t = 1` for `v = 0` and `t = 2 · 3 ^ (v - 1)` for `v ≥ 1`. -/
theorem exists_t (v : ℕ) :
    ∃ t, 1 ≤ t ∧ t ≤ max 1 (3 ^ v) ∧ ∃ w, ¬ 3 ∣ w ∧ 2 ^ t - 1 = 3 ^ v * w := by
  rcases Nat.eq_zero_or_pos v with hv | hv
  · subst hv; exact ⟨1, le_rfl, by simp, 1, by decide, by norm_num⟩
  have hp1 : 1 ≤ 3 ^ (v - 1) := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨2 * 3 ^ (v - 1), by omega, ?_, ?_⟩
  · have e3 : 3 ^ v = 3 * 3 ^ (v - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e3]; exact le_max_of_le_right (by omega)
  · have h2le : 2 ≤ 2 ^ (2 * 3 ^ (v - 1)) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * 3 ^ (v - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hne : 2 ^ (2 * 3 ^ (v - 1)) - 1 ≠ 0 := by omega
    obtain ⟨w, hw, he⟩ := exists_pow_mul_of_padicValNat _ hne
    have e4 : (2 : ℕ) ^ (2 * 3 ^ (v - 1)) = 4 ^ (3 ^ (v - 1)) := by rw [pow_mul]; norm_num
    have hval : padicValNat 3 (2 ^ (2 * 3 ^ (v - 1)) - 1) = v := by
      rw [e4, padicValNat_four_pow_sub_one _ (by positivity), padicValNat.prime_pow]
      omega
    exact ⟨w, hw, by rw [hval] at he; exact he⟩

/-! ## Covering at level 1 when `2 n - 1 = 3 ^ k` -/

theorem gcd_pow_three (k v u : ℕ) (hv : v ≤ k) (hu : ¬ 3 ∣ u) :
    Nat.gcd (3 ^ v * u) (3 ^ k) = 3 ^ v := by
  have hk : 3 ^ k = 3 ^ v * 3 ^ (k - v) := by rw [← pow_add, Nat.add_sub_cancel' hv]
  rw [hk, Nat.gcd_mul_left]
  have : Nat.Coprime u (3 ^ (k - v)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hu).symm
  rw [this.gcd_eq_one, mul_one]

/-- A nonzero `r < 3 ^ k` has `3`-adic valuation at most `k`. -/
theorem val_le_of_lt (k r u : ℕ) (hr : r < 3 ^ k) (hu : ¬ 3 ∣ u)
    (hru : r = 3 ^ padicValNat 3 r * u) : padicValNat 3 r ≤ k := by
  by_contra hlt
  have h1 : 3 ^ k < 3 ^ padicValNat 3 r := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu)
  have h2 : 3 ^ padicValNat 3 r ≤ r := by
    conv_rhs => rw [hru]
    exact Nat.le_mul_of_pos_right _ hu0
  omega

/-- The covering hypothesis of `good1_card_le_cover` with threshold `G = log₂ n`. -/
theorem cover_three_pow (n k : ℕ) (hk : 2 * n = 3 ^ k + 1) (hK : 1 ≤ Nat.log 2 n) :
    ∀ r : ℕ, 1 ≤ r → r ≤ 2 * n - 2 → Nat.gcd r (2 * n - 1) ≤ Nat.log 2 n →
      ∃ s j k' : ℕ, 1 ≤ s ∧ s ≤ 2 * n - 2 ∧ ((s : ℤ) + 1 ≡ 2 ^ k' [ZMOD (2 * (n : ℤ) + 1)]) ∧
        ((r : ℤ) ≡ 2 ^ j * s [ZMOD (2 * (n : ℤ) - 1)]) := by
  intro r hr1 hr2 hg
  have hM : 2 * n - 1 = 3 ^ k := by rw [hk, Nat.add_sub_cancel]
  rw [hM] at hg
  obtain ⟨u, hu, hru⟩ := exists_pow_mul_of_padicValNat r (by omega)
  have hvk := val_le_of_lt k r u (by omega) hu hru
  have hg' : 3 ^ padicValNat 3 r ≤ Nat.log 2 n := by
    have := gcd_pow_three k (padicValNat 3 r) u hvk hu
    rw [← hru] at this
    rw [this] at hg; exact hg
  obtain ⟨t, ht1, htv, w, hw, htw⟩ := exists_t (padicValNat 3 r)
  have htK : t ≤ Nat.log 2 n := le_trans htv (max_le hK hg')
  have hn0 : n ≠ 0 := by omega
  have h2t : 2 ^ t ≤ n :=
    le_trans (Nat.pow_le_pow_right (by norm_num) htK) (Nat.pow_log_le_self 2 hn0)
  have h2t1 : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht1
  obtain ⟨j, hj⟩ := exists_orbit_pow_three k (padicValNat 3 r) u w hvk hu hw
  set P := 2 ^ t with hP
  refine ⟨P - 1, j, t, by omega, by omega, ?_, ?_⟩
  · have e : ((2 ^ t - 1 : ℕ) : ℤ) + 1 = 2 ^ t := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]
  · have hM' : (2 * (n : ℤ) - 1) = ((3 ^ k : ℕ) : ℤ) := by
      have e : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← e, hM]
    rw [hM', htw]
    have hj' := Int.natCast_modEq_iff.mpr hj
    rw [← hru] at hj'
    push_cast at hj' ⊢
    exact hj'

/-- Residues `r ∈ (0, 2 n - 2]` with `gcd(r, 3 ^ k) > log₂ n` are all divisible by
`3 ^ (log₃ (log₂ n) + 1)`. -/
theorem large_gcd_card_three_pow (n k : ℕ) (hk : 2 * n = 3 ^ k + 1) :
    ((Finset.Ioc 0 (2 * n - 2)).filter fun r => Nat.log 2 n < Nat.gcd r (2 * n - 1)).card ≤
      (2 * n - 2) / 3 ^ (Nat.log 3 (Nat.log 2 n) + 1) := by
  classical
  have hM : 2 * n - 1 = 3 ^ k := by rw [hk, Nat.add_sub_cancel]
  have hsub : ((Finset.Ioc 0 (2 * n - 2)).filter fun r => Nat.log 2 n < Nat.gcd r (2 * n - 1)) ⊆
      (Finset.Ioc 0 (2 * n - 2)).filter fun r => 3 ^ (Nat.log 3 (Nat.log 2 n) + 1) ∣ r := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢
    obtain ⟨⟨hr0, hr2⟩, hg⟩ := hr
    refine ⟨⟨hr0, hr2⟩, ?_⟩
    rw [hM] at hg
    obtain ⟨u, hu, hru⟩ := exists_pow_mul_of_padicValNat r (by omega)
    have hvk := val_le_of_lt k r u (by omega) hu hru
    have hgv := gcd_pow_three k (padicValNat 3 r) u hvk hu
    rw [← hru] at hgv
    rw [hgv] at hg
    have hVv : Nat.log 3 (Nat.log 2 n) + 1 ≤ padicValNat 3 r := by
      by_contra hlt
      have hle : padicValNat 3 r ≤ Nat.log 3 (Nat.log 2 n) := by omega
      rcases Nat.eq_zero_or_pos (Nat.log 2 n) with h0 | h0
      · have := Nat.log_eq_zero_iff.mp h0
        omega
      have h1 : 3 ^ padicValNat 3 r ≤ 3 ^ Nat.log 3 (Nat.log 2 n) :=
        Nat.pow_le_pow_right (by norm_num) hle
      have h2 := Nat.pow_log_le_self 3 (Nat.pos_iff_ne_zero.mp h0)
      omega
    rw [hru]
    exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 3 hVv) u
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  exact Nat.Ioc_filter_dvd_card_eq_div _ _

/-! ## The theorem -/

/-- **Ferudun's conjecture on the family `2 n - 1 = 3 ^ k`.** For every `k`, if
`2 n = 3 ^ k + 1` then `a n ≥ n² - 5 n`. -/
theorem conj_of_two_mul_sub_one_eq_three_pow (n k T : ℕ) (hk : 2 * n = 3 ^ k + 1)
    (h : a n = some T) : n ^ 2 ≤ T + 5 * n := by
  apply conj_of_level1 n T h
  rcases Nat.eq_zero_or_pos (Nat.log 2 n) with h0 | hK
  · rw [h0, mul_zero]; exact Nat.zero_le _
  have hc := good1_card_le_cover n (Nat.log 2 n) (cover_three_pow n k hk hK)
  have hl := large_gcd_card_three_pow n k hk
  have hlt : Nat.log 2 n < 3 ^ (Nat.log 3 (Nat.log 2 n) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  calc (goodSet n 1).card * Nat.log 2 n
      ≤ ((2 * n - 2) / 3 ^ (Nat.log 3 (Nat.log 2 n) + 1)) * 3 ^ (Nat.log 3 (Nat.log 2 n) + 1) :=
        Nat.mul_le_mul (hc.trans hl) hlt.le
    _ ≤ 2 * n - 2 := Nat.div_mul_le_self _ _
    _ ≤ 4 * n := by omega

/-- Along the family: for every `k`, with `n = (3 ^ k + 1) / 2`, the `n`-th return time `T`
exists and `n² ≤ T + 5 n`, i.e. `a n ≥ n² - 5 n`. -/
theorem conj_three_pow_family (k : ℕ) :
    ∃ T, a ((3 ^ k + 1) / 2) = some T ∧ ((3 ^ k + 1) / 2) ^ 2 ≤ T + 5 * ((3 ^ k + 1) / 2) := by
  obtain ⟨T, hT, -⟩ := return_time_exists ((3 ^ k + 1) / 2)
  refine ⟨T, hT, conj_of_two_mul_sub_one_eq_three_pow _ k T ?_ hT⟩
  have hodd : Odd (3 ^ k) := Odd.pow (by decide)
  obtain ⟨c, hc⟩ := hodd
  omega

end OeisA399658
