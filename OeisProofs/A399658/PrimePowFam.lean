import OeisProofs.A399658.Level1
import OeisProofs.A399658.Main
import Mathlib.NumberTheory.Multiplicity

/-!
# Ferudun's conjecture `a n ≥ n² - 5 n` when `2 n - 1` is a power of a suitable prime

Let `p` be an odd prime such that `2` is a primitive root modulo `p` and `p` is not a Wieferich
prime (`p² ∤ 2 ^ (p - 1) - 1`); equivalently, `2` is a primitive root modulo `p²`, hence modulo
every power of `p`. Then for every `k`, at `n = (p ^ k + 1) / 2` (that is, `2 n - 1 = p ^ k`) the
return time satisfies `a n ≥ n² - 5 n`.

This generalises `ThreeFam.lean` (`p = 3`). Corollaries are stated for the primes below 100 with
primitive root `2`: 3, 5, 11, 13, 19, 29, 37, 53, 59, 61, 67, 83.

Proof: the level-1 test `conj_of_level1`, through `good1_card_le_cover`.
* Modulo `p ^ k` the doubling orbit of a nonzero residue is its whole `p`-adic valuation class.
* `2 ^ t - 1` has `p`-adic valuation `v` for `t = (p - 1) · p ^ (v - 1)` (`v ≥ 1`, lifting the
  exponent) and `0` for `t = 1`; with `2 ^ t ≤ n` this covers every `v` with `p ^ v ≤ log₂ n`.
* Only residues divisible by `p ^ V`, `V = log_p (log₂ n) + 1`, can be good at level 1; there are
  at most `(2 n - 2) / p ^ V` of them, and `p ^ V > log₂ n`.
-/

namespace OeisA399658.PrimePow

open OeisA399658

/-- The hypotheses on `p`: an odd prime with `2` a primitive root modulo `p ^ 2`. -/
structure Good (p : ℕ) : Prop where
  prime : p.Prime
  odd : p ≠ 2
  prim : ∀ d, d < p - 1 → 0 < d → 2 ^ d % p ≠ 1
  wief : ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1

variable {p : ℕ}

theorem Good.three_le (hp : Good p) : 3 ≤ p := by
  have := hp.prime.two_le; have := hp.odd; omega

theorem Good.coprime_two (hp : Good p) : Nat.Coprime p 2 :=
  (Nat.Prime.coprime_iff_not_dvd hp.prime).mpr fun h =>
    hp.odd (Nat.le_antisymm (Nat.le_of_dvd (by norm_num) h) hp.prime.two_le)

theorem Good.fermat (hp : Good p) : 2 ^ (p - 1) ≡ 1 [MOD p] := by
  have h := Nat.ModEq.pow_totient (n := p) (x := 2) hp.coprime_two.symm
  rwa [Nat.totient_prime hp.prime] at h

theorem Good.dvd_of_modEq_p (hp : Good p) (d : ℕ) (h : 2 ^ d ≡ 1 [MOD p]) : p - 1 ∣ d := by
  have hp1 : 0 < p - 1 := by have := hp.three_le; omega
  have e : 2 ^ d = (2 ^ (p - 1)) ^ (d / (p - 1)) * 2 ^ (d % (p - 1)) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h2 : 2 ^ (d % (p - 1)) ≡ 1 [MOD p] := by
    have := (hp.fermat.pow (d / (p - 1))).mul_right (2 ^ (d % (p - 1)))
    rw [one_pow, one_mul, ← e] at this
    exact this.symm.trans h
  by_contra hnd
  have hr : 0 < d % (p - 1) := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have hlt : 1 < p := hp.prime.one_lt
  exact hp.prim _ (Nat.mod_lt _ hp1) hr (by
    have := h2; unfold Nat.ModEq at this; rwa [Nat.one_mod_eq_one.mpr (by omega)] at this)

/-- Lifting the exponent at `x = 2 ^ (p - 1)`. -/
theorem Good.val_pow_sub_one (hp : Good p) (e : ℕ) (he : e ≠ 0) :
    padicValNat p ((2 ^ (p - 1)) ^ e - 1) = 1 + padicValNat p e := by
  have := Fact.mk hp.prime
  have hodd : Odd p := hp.prime.eq_two_or_odd'.resolve_left hp.odd
  have h3 := hp.three_le
  have hx1 : 1 < 2 ^ (p - 1) := Nat.one_lt_two_pow (by omega)
  have hdvd : p ∣ 2 ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' hx1.le).mp hp.fermat.symm
  have hnd : ¬ p ∣ 2 ^ (p - 1) := fun h => by
    have := (Nat.Prime.dvd_of_dvd_pow hp.prime h)
    exact hp.odd (Nat.le_antisymm (Nat.le_of_dvd (by norm_num) this) hp.prime.two_le)
  have h := padicValNat.pow_sub_pow (p := p) (x := 2 ^ (p - 1)) (y := 1) hodd hx1
    (by simpa using hdvd) hnd he
  rw [one_pow] at h
  rw [h]
  have hv1 : padicValNat p (2 ^ (p - 1) - 1) = 1 := by
    have hne : 2 ^ (p - 1) - 1 ≠ 0 := by omega
    have hge : 1 ≤ padicValNat p (2 ^ (p - 1) - 1) := by
      rcases (padicValNat_dvd_iff 1 (2 ^ (p - 1) - 1)).mp (by simpa using hdvd) with h0 | h0
      · exact absurd h0 hne
      · exact h0
    have hle : padicValNat p (2 ^ (p - 1) - 1) < 2 := by
      by_contra hc
      exact hp.wief ((padicValNat_dvd_iff 2 _).mpr (Or.inr (by omega)))
    omega
  rw [hv1]

/-- If `2 ^ d ≡ 1 (mod p ^ m)` with `m ≥ 1`, then `(p - 1) · p ^ (m - 1) ∣ d`. -/
theorem Good.ord_dvd (hp : Good p) (m d : ℕ) (hm : 1 ≤ m) (h : 2 ^ d ≡ 1 [MOD p ^ m]) :
    (p - 1) * p ^ (m - 1) ∣ d := by
  have := Fact.mk hp.prime
  have hpd : 2 ^ d ≡ 1 [MOD p] := Nat.ModEq.of_dvd (dvd_pow_self p (by omega)) h
  obtain ⟨e, rfl⟩ := hp.dvd_of_modEq_p d hpd
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he; simp
  have hd : p ^ m ∣ (2 ^ (p - 1)) ^ e - 1 := by
    have h' := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp h.symm
    rwa [pow_mul] at h'
  have hx1 : 1 < 2 ^ (p - 1) := Nat.one_lt_two_pow (by have := hp.three_le; omega)
  have hne : (2 ^ (p - 1)) ^ e - 1 ≠ 0 := by
    have : 1 < (2 ^ (p - 1)) ^ e := Nat.one_lt_pow (by omega) hx1
    omega
  have hle : m ≤ padicValNat p ((2 ^ (p - 1)) ^ e - 1) := by
    rcases (padicValNat_dvd_iff m _).mp hd with h0 | h0
    · exact absurd h0 hne
    · exact h0
  rw [hp.val_pow_sub_one e he.ne'] at hle
  have he3 : p ^ (m - 1) ∣ e := (padicValNat_dvd_iff (m - 1) e).mpr (Or.inr (by omega))
  exact Nat.mul_dvd_mul_left (p - 1) he3

/-- `2` is a primitive root modulo every power of `p`. -/
theorem Good.exists_two_pow_modEq (hp : Good p) (m u : ℕ) (hu : ¬ p ∣ u) :
    ∃ j, 2 ^ j ≡ u [MOD p ^ m] := by
  classical
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact ⟨0, Nat.modEq_one⟩
  have hpos : 0 < p ^ m := pow_pos hp.prime.pos m
  have hcop2 : Nat.Coprime (p ^ m) 2 := Nat.Coprime.pow_left _ hp.coprime_two
  set S := (Finset.range ((p - 1) * p ^ (m - 1))).image (fun j => 2 ^ j % p ^ m) with hS
  set T := (Finset.range (p ^ m)).filter (Nat.Coprime (p ^ m)) with hT
  have hTcard : T.card = (p - 1) * p ^ (m - 1) := by
    have h1 : T.card = Nat.totient (p ^ m) := by rw [Nat.totient_eq_card_coprime]
    rw [h1, Nat.totient_prime_pow hp.prime hm, mul_comm]
  have hST : S ⊆ T := by
    intro x hx
    rw [hS, Finset.mem_image] at hx
    obtain ⟨j, -, rfl⟩ := hx
    rw [hT, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hpos, ?_⟩
    have hc : Nat.Coprime (p ^ m) (2 ^ j) := Nat.Coprime.pow_right _ hcop2
    unfold Nat.Coprime at hc ⊢
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact hc
  have key : ∀ i j : ℕ, i ≤ j → j < (p - 1) * p ^ (m - 1) →
      2 ^ i % p ^ m = 2 ^ j % p ^ m → i = j := by
    intro i j hij hj he
    have he' : 2 ^ i * 1 ≡ 2 ^ i * 2 ^ (j - i) [MOD p ^ m] := by
      rw [mul_one, ← pow_add, Nat.add_sub_cancel' hij]
      exact he
    have hc : Nat.gcd (p ^ m) (2 ^ i) = 1 := Nat.Coprime.pow_right _ hcop2
    have h1 := Nat.ModEq.cancel_left_of_coprime hc he'
    have hdv := hp.ord_dvd m (j - i) hm h1.symm
    have : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdv (by omega)
    omega
  have hScard : S.card = (p - 1) * p ^ (m - 1) := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases le_total i j with h | h
    · exact key i j h hj hij
    · exact (key j i h hi hij.symm).symm
  have hEq : S = T := Finset.eq_of_subset_of_card_le hST (by rw [hScard, hTcard])
  have hmem : u % p ^ m ∈ T := by
    rw [hT, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hpos, ?_⟩
    have hc : Nat.Coprime (p ^ m) u :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.prime).mpr hu)
    unfold Nat.Coprime at hc ⊢
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact hc
  rw [← hEq, hS, Finset.mem_image] at hmem
  obtain ⟨j, -, hj⟩ := hmem
  exact ⟨j, hj⟩

/-- Doubling acts transitively on residues mod `p ^ k` of a given valuation `v ≤ k`. -/
theorem Good.exists_orbit (hp : Good p) (k v u w : ℕ) (hv : v ≤ k) (hu : ¬ p ∣ u)
    (hw : ¬ p ∣ w) : ∃ j, p ^ v * u ≡ 2 ^ j * (p ^ v * w) [MOD p ^ k] := by
  obtain ⟨j1, h1⟩ := hp.exists_two_pow_modEq (k - v) u hu
  obtain ⟨j2, h2⟩ := hp.exists_two_pow_modEq (k - v) w hw
  have hφpos : 1 ≤ Nat.totient (p ^ (k - v)) :=
    Nat.totient_pos.mpr (pow_pos hp.prime.pos _)
  have hE : 2 ^ Nat.totient (p ^ (k - v)) ≡ 1 [MOD p ^ (k - v)] :=
    Nat.ModEq.pow_totient (Nat.Coprime.pow_right _ hp.coprime_two.symm)
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hφpos
  rw [hc] at hE
  refine ⟨j1 + c * j2, ?_⟩
  have e1 : 2 ^ (j1 + c * j2) * 2 ^ j2 = 2 ^ j1 * (2 ^ (1 + c)) ^ j2 := by
    rw [← pow_add, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hmain : u ≡ 2 ^ (j1 + c * j2) * w [MOD p ^ (k - v)] := by
    calc u ≡ 2 ^ j1 [MOD p ^ (k - v)] := h1.symm
      _ = 2 ^ j1 * 1 ^ j2 := by simp
      _ ≡ 2 ^ j1 * (2 ^ (1 + c)) ^ j2 [MOD p ^ (k - v)] := (hE.symm.pow j2).mul_left _
      _ = 2 ^ (j1 + c * j2) * 2 ^ j2 := e1.symm
      _ ≡ 2 ^ (j1 + c * j2) * w [MOD p ^ (k - v)] := h2.mul_left _
  have h3 := hmain.mul_left' (p ^ v)
  rw [← pow_add, Nat.add_sub_cancel' hv] at h3
  calc p ^ v * u ≡ p ^ v * (2 ^ (j1 + c * j2) * w) [MOD p ^ k] := h3
    _ = 2 ^ (j1 + c * j2) * (p ^ v * w) := by ring

theorem Good.exists_pow_mul (hp : Good p) (x : ℕ) (hx : x ≠ 0) :
    ∃ w, ¬ p ∣ w ∧ x = p ^ padicValNat p x * w := by
  have := Fact.mk hp.prime
  obtain ⟨w, hw⟩ := pow_padicValNat_dvd (p := p) (n := x)
  refine ⟨w, fun h3 => ?_, hw⟩
  obtain ⟨c, rfl⟩ := h3
  have hd : p ^ (padicValNat p x + 1) ∣ x :=
    Dvd.intro c (by rw [pow_succ, mul_assoc]; exact hw.symm)
  exact pow_succ_padicValNat_not_dvd hx hd

/-- For every `v` there is `t` with `1 ≤ t ≤ max 1 (p ^ v)` and `v_p(2 ^ t - 1) = v`. -/
theorem Good.exists_t (hp : Good p) (v : ℕ) :
    ∃ t, 1 ≤ t ∧ t ≤ max 1 (p ^ v) ∧ ∃ w, ¬ p ∣ w ∧ 2 ^ t - 1 = p ^ v * w := by
  have := Fact.mk hp.prime
  have h3 := hp.three_le
  rcases Nat.eq_zero_or_pos v with hv | hv
  · subst hv
    refine ⟨1, le_rfl, by simp, 1, fun h => ?_, by norm_num⟩
    have := Nat.le_of_dvd one_pos h; omega
  have hp1 : 1 ≤ p ^ (v - 1) := Nat.one_le_pow _ _ hp.prime.pos
  have ht1 : 1 ≤ (p - 1) * p ^ (v - 1) := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  refine ⟨(p - 1) * p ^ (v - 1), ht1, ?_, ?_⟩
  · have e3 : p ^ v = p * p ^ (v - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e3]
    exact le_max_of_le_right (Nat.mul_le_mul_right _ (by omega))
  · have h2le : 2 ≤ 2 ^ ((p - 1) * p ^ (v - 1)) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ((p - 1) * p ^ (v - 1)) := Nat.pow_le_pow_right (by norm_num) ht1
    have hne : 2 ^ ((p - 1) * p ^ (v - 1)) - 1 ≠ 0 := by omega
    obtain ⟨w, hw, he⟩ := hp.exists_pow_mul _ hne
    have hval : padicValNat p (2 ^ ((p - 1) * p ^ (v - 1)) - 1) = v := by
      rw [pow_mul, hp.val_pow_sub_one _ (by omega), padicValNat.prime_pow]
      omega
    exact ⟨w, hw, by rw [hval] at he; exact he⟩

theorem Good.gcd_pow (hp : Good p) (k v u : ℕ) (hv : v ≤ k) (hu : ¬ p ∣ u) :
    Nat.gcd (p ^ v * u) (p ^ k) = p ^ v := by
  have hk : p ^ k = p ^ v * p ^ (k - v) := by rw [← pow_add, Nat.add_sub_cancel' hv]
  rw [hk, Nat.gcd_mul_left]
  have : Nat.Coprime u (p ^ (k - v)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.prime).mpr hu).symm
  rw [this.gcd_eq_one, mul_one]

theorem Good.val_le_of_lt (hp : Good p) (k r u : ℕ) (hr : r < p ^ k) (hu : ¬ p ∣ u)
    (hru : r = p ^ padicValNat p r * u) : padicValNat p r ≤ k := by
  by_contra hlt
  have h1 : p ^ k < p ^ padicValNat p r := Nat.pow_lt_pow_right hp.prime.one_lt (by omega)
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu)
  have h2 : p ^ padicValNat p r ≤ r := by
    conv_rhs => rw [hru]
    exact Nat.le_mul_of_pos_right _ hu0
  omega

/-- The covering hypothesis of `good1_card_le_cover` with threshold `G = log₂ n`. -/
theorem Good.cover (hp : Good p) (n k : ℕ) (hk : 2 * n = p ^ k + 1) (hK : 1 ≤ Nat.log 2 n) :
    ∀ r : ℕ, 1 ≤ r → r ≤ 2 * n - 2 → Nat.gcd r (2 * n - 1) ≤ Nat.log 2 n →
      ∃ s j k' : ℕ, 1 ≤ s ∧ s ≤ 2 * n - 2 ∧ ((s : ℤ) + 1 ≡ 2 ^ k' [ZMOD (2 * (n : ℤ) + 1)]) ∧
        ((r : ℤ) ≡ 2 ^ j * s [ZMOD (2 * (n : ℤ) - 1)]) := by
  intro r hr1 hr2 hg
  have hM : 2 * n - 1 = p ^ k := by rw [hk, Nat.add_sub_cancel]
  rw [hM] at hg
  obtain ⟨u, hu, hru⟩ := hp.exists_pow_mul r (by omega)
  have hvk := hp.val_le_of_lt k r u (by omega) hu hru
  have hg' : p ^ padicValNat p r ≤ Nat.log 2 n := by
    have := hp.gcd_pow k (padicValNat p r) u hvk hu
    rw [← hru] at this
    rw [this] at hg; exact hg
  obtain ⟨t, ht1, htv, w, hw, htw⟩ := hp.exists_t (padicValNat p r)
  have htK : t ≤ Nat.log 2 n := le_trans htv (max_le hK hg')
  have hn0 : n ≠ 0 := by omega
  have h2t : 2 ^ t ≤ n :=
    le_trans (Nat.pow_le_pow_right (by norm_num) htK) (Nat.pow_log_le_self 2 hn0)
  have h2t1 : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht1
  obtain ⟨j, hj⟩ := hp.exists_orbit k (padicValNat p r) u w hvk hu hw
  set P := 2 ^ t with hP
  refine ⟨P - 1, j, t, by omega, by omega, ?_, ?_⟩
  · have e : ((P - 1 : ℕ) : ℤ) + 1 = 2 ^ t := by
      rw [Nat.cast_sub (by omega), hP]; push_cast; ring
    rw [e]
  · have hM' : (2 * (n : ℤ) - 1) = ((p ^ k : ℕ) : ℤ) := by
      have e : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← e, hM]
    rw [hM', htw]
    have hj' := Int.natCast_modEq_iff.mpr hj
    rw [← hru] at hj'
    push_cast at hj' ⊢
    exact hj'

theorem Good.large_gcd_card (hp : Good p) (n k : ℕ) (hk : 2 * n = p ^ k + 1) :
    ((Finset.Ioc 0 (2 * n - 2)).filter fun r => Nat.log 2 n < Nat.gcd r (2 * n - 1)).card ≤
      (2 * n - 2) / p ^ (Nat.log p (Nat.log 2 n) + 1) := by
  classical
  have hM : 2 * n - 1 = p ^ k := by rw [hk, Nat.add_sub_cancel]
  have hsub : ((Finset.Ioc 0 (2 * n - 2)).filter fun r => Nat.log 2 n < Nat.gcd r (2 * n - 1)) ⊆
      (Finset.Ioc 0 (2 * n - 2)).filter fun r => p ^ (Nat.log p (Nat.log 2 n) + 1) ∣ r := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢
    obtain ⟨⟨hr0, hr2⟩, hg⟩ := hr
    refine ⟨⟨hr0, hr2⟩, ?_⟩
    rw [hM] at hg
    obtain ⟨u, hu, hru⟩ := hp.exists_pow_mul r (by omega)
    have hvk := hp.val_le_of_lt k r u (by omega) hu hru
    have hgv := hp.gcd_pow k (padicValNat p r) u hvk hu
    rw [← hru] at hgv
    rw [hgv] at hg
    have hVv : Nat.log p (Nat.log 2 n) + 1 ≤ padicValNat p r := by
      by_contra hlt
      have hle : padicValNat p r ≤ Nat.log p (Nat.log 2 n) := by omega
      rcases Nat.eq_zero_or_pos (Nat.log 2 n) with h0 | h0
      · have := Nat.log_eq_zero_iff.mp h0
        omega
      have h1 : p ^ padicValNat p r ≤ p ^ Nat.log p (Nat.log 2 n) :=
        Nat.pow_le_pow_right hp.prime.pos hle
      have h2 := Nat.pow_log_le_self p (Nat.pos_iff_ne_zero.mp h0)
      omega
    rw [hru]
    exact Dvd.dvd.mul_right (Nat.pow_dvd_pow p hVv) u
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  exact Nat.Ioc_filter_dvd_card_eq_div _ _

/-- **Ferudun's conjecture on the family `2 n - 1 = p ^ k`**, for `p` an odd prime with `2` a
primitive root modulo `p ^ 2`. -/
theorem conj_of_two_mul_sub_one_eq_prime_pow (hp : Good p) (n k T : ℕ)
    (hk : 2 * n = p ^ k + 1) (h : a n = some T) : n ^ 2 ≤ T + 5 * n := by
  apply conj_of_level1 n T h
  rcases Nat.eq_zero_or_pos (Nat.log 2 n) with h0 | hK
  · rw [h0, mul_zero]; exact Nat.zero_le _
  have hc := good1_card_le_cover n (Nat.log 2 n) (hp.cover n k hk hK)
  have hl := hp.large_gcd_card n k hk
  have hlt : Nat.log 2 n < p ^ (Nat.log p (Nat.log 2 n) + 1) :=
    Nat.lt_pow_succ_log_self hp.prime.one_lt _
  calc (goodSet n 1).card * Nat.log 2 n
      ≤ ((2 * n - 2) / p ^ (Nat.log p (Nat.log 2 n) + 1)) * p ^ (Nat.log p (Nat.log 2 n) + 1) :=
        Nat.mul_le_mul (hc.trans hl) hlt.le
    _ ≤ 2 * n - 2 := Nat.div_mul_le_self _ _
    _ ≤ 4 * n := by omega

/-- Along the family: for every `k`, at `n = (p ^ k + 1) / 2`, `a n ≥ n² - 5 n`. -/
theorem conj_prime_pow_family (hp : Good p) (k : ℕ) :
    ∃ T, a ((p ^ k + 1) / 2) = some T ∧
      ((p ^ k + 1) / 2) ^ 2 ≤ T + 5 * ((p ^ k + 1) / 2) := by
  obtain ⟨T, hT, -⟩ := return_time_exists ((p ^ k + 1) / 2)
  refine ⟨T, hT, conj_of_two_mul_sub_one_eq_prime_pow hp _ k T ?_ hT⟩
  have hodd : Odd (p ^ k) := Odd.pow (hp.prime.eq_two_or_odd'.resolve_left hp.odd)
  obtain ⟨c, hc⟩ := hodd
  omega

/-! ## The primes below 100 with primitive root `2` -/

theorem good_3 : Good 3 := ⟨by norm_num, by norm_num, by decide, by decide⟩
theorem good_5 : Good 5 := ⟨by norm_num, by norm_num, by decide, by decide⟩
theorem good_11 : Good 11 := ⟨by norm_num, by norm_num, by decide, by decide⟩
theorem good_13 : Good 13 := ⟨by norm_num, by norm_num, by decide, by decide⟩
theorem good_19 : Good 19 := ⟨by norm_num, by norm_num, by decide, by decide⟩
theorem good_29 : Good 29 := ⟨by norm_num, by norm_num, by decide, by decide⟩
theorem good_37 : Good 37 := ⟨by norm_num, by norm_num, by decide, by decide⟩
theorem good_53 : Good 53 := ⟨by norm_num, by norm_num, by decide, by decide⟩
theorem good_59 : Good 59 := ⟨by norm_num, by norm_num, by decide, by decide⟩
theorem good_61 : Good 61 := ⟨by norm_num, by norm_num, by decide, by decide⟩
theorem good_67 : Good 67 := ⟨by norm_num, by norm_num, by decide, by decide⟩
theorem good_83 : Good 83 := ⟨by norm_num, by norm_num, by decide, by decide⟩

/-- The conjecture holds at every `n` with `2 n - 1` a power of one of
3, 5, 11, 13, 19, 29, 37, 53, 59, 61, 67, 83. -/
theorem conj_small_prime_pows (p n k T : ℕ)
    (hp : p ∈ ({3, 5, 11, 13, 19, 29, 37, 53, 59, 61, 67, 83} : Finset ℕ))
    (hk : 2 * n = p ^ k + 1) (h : a n = some T) : n ^ 2 ≤ T + 5 * n := by
  have hg : Good p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [good_3, good_5, good_11, good_13, good_19, good_29, good_37, good_53, good_59,
      good_61, good_67, good_83]
  exact conj_of_two_mul_sub_one_eq_prime_pow hg n k T hk h

end OeisA399658.PrimePow
