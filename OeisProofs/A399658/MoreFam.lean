import OeisProofs.A399658.PrimePowFam

/-!
# Two more prime-power families for Ferudun's conjecture `a n ≥ n² - 5 n`

Throughout, `p` is an odd prime with `2` a primitive root modulo `p ^ 2` (`PrimePow.Good p`).

* **`2 n + 1 = p ^ k` (level 0).** Then no coordinate is good at level 1, and exactly
  `a n = n² - n + (p - 1) · p ^ (k - 1)`; in particular `a n ≥ n² - 5 n`
  (`a_eq_of_two_mul_add_one_eq_prime_pow`).
  Proof: a power of `2` modulo `p ^ k` is the same as a unit. For a mirrored coordinate `R`
  divisible by `p`, the next point `2 (R - 1) mod (2 n - 1)` of the doubling orbit of `R - 1`
  has `s + 1 ≡ ±1 (mod p)`, because `2 n - 1 = p ^ k - 2 ≡ -2 (mod p)`; so the orbit always meets
  a shifted unit.
* **`2 n - 3 = p ^ k` (level 2).** New level-2 test `conj_of_level2`: the bound holds whenever
  `#G₂ · log₂ n ≤ 2 n`. With `b = 2 ^ t + 1` (bad at level 1) the shifted values `b - 2 = 2 ^ t - 1`
  cover every `p`-adic valuation class modulo `p ^ k` with `p ^ v ≤ log₂ n`, as in
  `PrimePowFam.lean` (`conj_of_two_mul_sub_three_eq_prime_pow`).
-/

namespace OeisA399658.PrimePow

open OeisA399658

variable {p : ℕ}

/-! ## Level 0: `2 n + 1 = p ^ k` -/

/-- A residue prime to `p` is a power of `2` modulo `2 n + 1 = p ^ k`. -/
theorem Good.bad0_of_not_dvd (hp : Good p) (n k b : ℕ) (hk : 2 * n + 1 = p ^ k)
    (hb : ¬ p ∣ b) : ∃ e : ℕ, ((b : ℤ) ≡ 2 ^ e [ZMOD (2 * (n : ℤ) + 1)]) := by
  obtain ⟨e, he⟩ := hp.exists_two_pow_modEq k b hb
  refine ⟨e, ?_⟩
  have h1 : (2 * (n : ℤ) + 1) = ((p ^ k : ℕ) : ℤ) := by rw [← hk]; push_cast; ring
  rw [h1]
  have := (Int.natCast_modEq_iff.mpr he).symm
  push_cast at this ⊢
  exact this

theorem Good.cover_plus (hp : Good p) (n k : ℕ) (hk : 2 * n + 1 = p ^ k) :
    ∀ r : ℕ, 1 ≤ r → r ≤ 2 * n - 2 → Nat.gcd r (2 * n - 1) ≤ 2 * n →
      ∃ s j k' : ℕ, 1 ≤ s ∧ s ≤ 2 * n - 2 ∧ ((s : ℤ) + 1 ≡ 2 ^ k' [ZMOD (2 * (n : ℤ) + 1)]) ∧
        ((r : ℤ) ≡ 2 ^ j * s [ZMOD (2 * (n : ℤ) - 1)]) := by
  intro r hr1 hr2 _
  have h3 := hp.three_le
  by_cases hpr : p ∣ r + 1
  · set M := 2 * n - 1 with hM
    have hM3 : 3 ≤ M := by omega
    have hMcop : Nat.Coprime 2 M := by
      rw [Nat.coprime_two_left, Nat.odd_iff]; omega
    set s := (2 * r) % M with hs
    have hsM : s < M := Nat.mod_lt _ (by omega)
    have hq : 2 * r = s + M * ((2 * r) / M) := by rw [hs]; exact (Nat.mod_add_div _ _).symm
    have hqle : (2 * r) / M ≤ 1 := by
      have : 2 * r < M * 2 := by omega
      have := Nat.div_lt_of_lt_mul this
      omega
    have hs1 : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      have hdvd : M ∣ 2 * r := Nat.dvd_of_mod_eq_zero (by rw [← hs, hs0])
      have h' := Nat.Coprime.dvd_of_dvd_mul_left hMcop.symm hdvd
      have := Nat.le_of_dvd (by omega) h'
      omega
    have hpM : p ∣ M + 2 := by
      have e2 : M + 2 = p ^ k := by omega
      rw [e2]
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hk; omega
      · exact dvd_pow_self p (by omega)
    have hnd : ¬ p ∣ s + 1 := by
      intro hd
      have hp1 : ¬ p ∣ 1 := fun h => absurd (Nat.le_of_dvd one_pos h) (by omega)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hqle with h0 | h0
      · rw [h0, mul_zero, add_zero] at hq
        have e : s + 1 + 1 = 2 * (r + 1) := by omega
        have h2 : p ∣ s + 1 + 1 := by rw [e]; exact Dvd.dvd.mul_left hpr 2
        exact hp1 ((Nat.dvd_add_right hd).mp h2)
      · rw [h0, mul_one] at hq
        have e : s + 1 + (M + 2) = 2 * (r + 1) + 1 := by omega
        have h2 : p ∣ s + 1 + (M + 2) := dvd_add hd hpM
        rw [e] at h2
        exact hp1 ((Nat.dvd_add_right (Dvd.dvd.mul_left hpr 2)).mp h2)
    obtain ⟨e, he⟩ := hp.bad0_of_not_dvd n k (s + 1) hk hnd
    have hφ : 1 ≤ Nat.totient M := Nat.totient_pos.mpr (by omega)
    refine ⟨s, Nat.totient M - 1, e, hs1, by omega, by exact_mod_cast he, ?_⟩
    have hE : 2 ^ Nat.totient M ≡ 1 [MOD M] := Nat.ModEq.pow_totient hMcop
    have hsr : s ≡ 2 * r [MOD M] := Nat.mod_modEq _ _
    have hnat : r ≡ 2 ^ (Nat.totient M - 1) * s [MOD M] := by
      calc r = 1 * r := by ring
        _ ≡ 2 ^ Nat.totient M * r [MOD M] := (hE.symm).mul_right r
        _ = 2 ^ (Nat.totient M - 1) * (2 * r) := by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hφ]
        _ ≡ 2 ^ (Nat.totient M - 1) * s [MOD M] := (hsr.symm).mul_left _
    have hM' : (2 * (n : ℤ) - 1) = ((M : ℕ) : ℤ) := by
      rw [hM, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hM']
    have := Int.natCast_modEq_iff.mpr hnat
    push_cast at this
    exact this
  · obtain ⟨e, he⟩ := hp.bad0_of_not_dvd n k (r + 1) hk hpr
    refine ⟨r, 0, e, hr1, hr2, by push_cast at he; exact he, by rw [pow_zero, one_mul]⟩

/-- **No good coordinate at level 1 when `2 n + 1 = p ^ k`.** -/
theorem Good.good1_empty_plus (hp : Good p) (n k : ℕ) (hk : 2 * n + 1 = p ^ k) :
    goodSet n 1 = ∅ := by
  classical
  have hc := good1_card_le_cover n (2 * n) (hp.cover_plus n k hk)
  have he : ((Finset.Ioc 0 (2 * n - 2)).filter fun r => 2 * n < Nat.gcd r (2 * n - 1)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro r hr hlt
    rw [Finset.mem_Ioc] at hr
    rcases Nat.eq_zero_or_pos (2 * n - 1) with h0 | h0
    · rw [h0, Nat.gcd_zero_right] at hlt; omega
    have := Nat.gcd_le_right (m := r) (n := 2 * n - 1) h0
    omega
  rw [he, Finset.card_empty] at hc
  exact Finset.card_eq_zero.1 (Nat.le_zero.1 hc)

/-- The level-0 bad set is the set of units modulo `p ^ k`. -/
theorem Good.card_badSet_zero_plus (hp : Good p) (n k : ℕ) (hn : 1 ≤ n) (hk : 2 * n + 1 = p ^ k) :
    (badSet n 0).card = Nat.totient (p ^ k) := by
  classical
  have hN : (2 * (n : ℤ) + 1) = ((p ^ k : ℕ) : ℤ) := by rw [← hk]; push_cast; ring
  have hcard : (badSet n 0) =
      ((Finset.range (p ^ k)).filter (Nat.Coprime (p ^ k))).map Nat.castEmbedding := by
    ext R
    rw [mem_badSet, Finset.mem_map, bad_zero_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, hj⟩
      refine ⟨R.toNat, ?_, by simp; omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      have hR : ((R.toNat : ℕ) : ℤ) = R := Int.toNat_of_nonneg (by omega)
      refine ⟨by push_cast at h2; omega, ?_⟩
      -- R ≡ 2^j mod p^k, so R is a unit
      rw [hN, ← hR] at hj
      have hjn : R.toNat ≡ 2 ^ j [MOD p ^ k] := by
        have := Int.natCast_modEq_iff.mp (by exact hj)
        exact this
      have hc : Nat.Coprime (p ^ k) (2 ^ j) :=
        Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ hp.coprime_two)
      rw [Nat.Coprime, Nat.gcd_comm, Nat.ModEq.gcd_eq hjn, Nat.gcd_comm]
      exact hc
    · rintro ⟨x, hx, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨hxlt, hxc⟩ := hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [Nat.coprime_zero_right] at hxc
        rw [hxc] at hk
        omega
      have hxlt' : x < 2 * n + 1 := by rw [hk]; exact hxlt
      have hnd : ¬ p ∣ x := by
        intro hd
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0; simp at hk; omega
        have := Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega)) hxc
        exact (Nat.Prime.coprime_iff_not_dvd hp.prime).mp this hd
      obtain ⟨e, he⟩ := hp.bad0_of_not_dvd n k x hk hnd
      refine ⟨⟨?_, ?_⟩, e, ?_⟩
      · simp only [Nat.castEmbedding_apply]; push_cast; omega
      · simp only [Nat.castEmbedding_apply]; push_cast; omega
      · simpa using he
  rw [hcard, Finset.card_map, Nat.totient_eq_card_coprime]

/-- **Exact value on the family `2 n + 1 = p ^ k`:** `a n = n² - n + (p - 1) p ^ (k - 1)`. -/
theorem a_eq_of_two_mul_add_one_eq_prime_pow (hp : Good p) (n k T : ℕ) (hn : 1 ≤ n)
    (hk : 2 * n + 1 = p ^ k) (h : a n = some T) :
    T + n = n ^ 2 + p ^ (k - 1) * (p - 1) := by
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hk; omega
    · exact h0
  rw [a_eq_of_good1_empty n T hn h (hp.good1_empty_plus n k hk),
    hp.card_badSet_zero_plus n k hn hk, Nat.totient_prime_pow hp.prime hk1]

theorem conj_of_two_mul_add_one_eq_prime_pow (hp : Good p) (n k T : ℕ)
    (hk : 2 * n + 1 = p ^ k) (h : a n = some T) : n ^ 2 ≤ T + 5 * n := by
  apply conj_of_level1 n T h
  rw [hp.good1_empty_plus n k hk, Finset.card_empty, zero_mul]
  exact Nat.zero_le _


/-! ## Level 2: the test `#G₂ · log₂ n ≤ 2 n`, and `2 n - 3 = p ^ k` -/

theorem goodSet_sub_two (n i : ℕ) (h2 : 2 ≤ i) : goodSet n i ⊆ goodSet n 2 := by
  classical
  intro R hR
  simp only [goodSet, Finset.mem_filter, Finset.mem_Icc] at hR ⊢
  obtain ⟨⟨h1', h2'⟩, hb⟩ := hR
  refine ⟨⟨by push_cast at h1' ⊢; omega, by push_cast at h2' ⊢; omega⟩, fun hb2 => hb ?_⟩
  exact bad_mono n 2 i R hb2 h2 h1' h2'

/-- Deficit split at level 2. -/
theorem deficit_level2 (n T : ℕ) (h : a n = some T) :
    n * (n + 1) ≤ T + (goodSet n 0).card + (goodSet n 1).card +
      (goodSet n 2).card * Nat.log 2 n := by
  have hd := deficit_eq n T h
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp at hd ⊢
    · simp at hd; omega
  rw [← Finset.sum_range_add_sum_Ico _ hn] at hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hd
  have hpt : ∀ i ∈ Finset.Ico 2 n, (goodSet n i).card ≤
      if i < Nat.log 2 n + 1 then (goodSet n 2).card else 0 := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    split_ifs with hL
    · exact Finset.card_le_card (goodSet_sub_two n i hi.1)
    · have hbig : n < 2 ^ i :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) n)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [goodSet_empty n i hi.2 hbig]; simp
  have hs := Finset.sum_le_sum hpt
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at hs
  have hc : ((Finset.Ico 2 n).filter fun i => i < Nat.log 2 n + 1).card ≤ Nat.log 2 n :=
    calc ((Finset.Ico 2 n).filter fun i => i < Nat.log 2 n + 1).card
        ≤ (Finset.Ico 2 (Nat.log 2 n + 1)).card := Finset.card_le_card (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢; omega)
      _ ≤ Nat.log 2 n := by rw [Nat.card_Ico]; omega
  have hm := Nat.mul_le_mul_right (goodSet n 2).card hc
  rw [mul_comm (Nat.log 2 n)] at hm
  omega

/-- **Level-2 sufficient condition.** If `#goodSet n 2 · log₂ n ≤ 2 n` then `a n ≥ n² - 5 n`. -/
theorem conj_of_level2 (n T : ℕ) (h : a n = some T)
    (hG : (goodSet n 2).card * Nat.log 2 n ≤ 2 * n) : n ^ 2 ≤ T + 5 * n := by
  have hd := deficit_level2 n T h
  have g0 := good_add_bad n 0 (Nat.zero_le n)
  have e : n ^ 2 = n * n := sq n
  have h4 : n * (n + 1) = n * n + n := by ring
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  have g1 := good_add_bad n 1 hpos
  omega

theorem Good.good2_card (hp : Good p) (n k : ℕ) (hk : 2 * n = p ^ k + 3)
    (hK : 1 ≤ Nat.log 2 n) :
    (goodSet n 2).card ≤ (2 * n - 4) / p ^ (Nat.log p (Nat.log 2 n) + 1) := by
  classical
  set V := Nat.log p (Nat.log 2 n) + 1 with hV
  have hkZ : (2 * (n : ℤ)) = ((p ^ k : ℕ) : ℤ) + 3 := by exact_mod_cast hk
  have hn2 : 2 ≤ n := by
    have := Nat.pow_log_le_self 2 (show n ≠ 0 by rintro rfl; simp at hK)
    have h2 : 2 ^ 1 ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hK
    omega
  refine (Finset.card_le_card_of_injOn (fun R => (R - 2).toNat) ?_ ?_).trans
    (le_of_eq (Nat.Ioc_filter_dvd_card_eq_div (2 * n - 4) (p ^ V)))
  · intro R hR
    simp only [goodSet, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hR
    obtain ⟨⟨h1, h2⟩, hb⟩ := hR
    push_cast at h1 h2
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_contra hnd
    apply hb
    set r := (R - 2).toNat with hr
    have hrR : (r : ℤ) = R - 2 := Int.toNat_of_nonneg (by omega)
    have hr1 : 1 ≤ r := by omega
    have hrlt : r < p ^ k := by
      have : (r : ℤ) < ((p ^ k : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    obtain ⟨u, hu, hru⟩ := hp.exists_pow_mul r (by omega)
    have hvk := hp.val_le_of_lt k r u hrlt hu hru
    have hvV : padicValNat p r < V := by
      by_contra hc
      exact hnd (by rw [hru]; exact Dvd.dvd.mul_right (Nat.pow_dvd_pow p (by omega)) u)
    have hg' : p ^ padicValNat p r ≤ Nat.log 2 n := by
      have h1 : p ^ padicValNat p r ≤ p ^ Nat.log p (Nat.log 2 n) :=
        Nat.pow_le_pow_right hp.prime.pos (by omega)
      exact h1.trans (Nat.pow_log_le_self p (by omega))
    obtain ⟨t, ht1, htv, w, hw, htw⟩ := hp.exists_t (padicValNat p r)
    have htK : t ≤ Nat.log 2 n := le_trans htv (max_le hK hg')
    have h2t : 2 ^ t ≤ n :=
      le_trans (Nat.pow_le_pow_right (by norm_num) htK) (Nat.pow_log_le_self 2 (by omega))
    have h2t1 : 2 ≤ 2 ^ t := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht1
    obtain ⟨j, hj⟩ := hp.exists_orbit k (padicValNat p r) u w hvk hu hw
    set P := 2 ^ t with hP
    have hPZ : ((P : ℕ) : ℤ) = (2 : ℤ) ^ t := by rw [hP]; push_cast; ring
    -- b = 2^t + 1 is bad at level 1
    have hb1 : Bad n 1 ((P : ℤ) + 1) := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, bad_succ_iff]
      refine ⟨t, 2, by norm_num, by push_cast; omega, ⟨1, by simp⟩, ?_⟩
      rw [hPZ]; push_cast; ring_nf
      exact Int.ModEq.refl _
    rw [show (2 : ℕ) = 1 + 1 from rfl, bad_succ_iff]
    refine ⟨j, (P : ℤ) + 1, by push_cast; omega, by push_cast; omega, hb1, ?_⟩
    have hjZ := Int.natCast_modEq_iff.mpr hj
    rw [← hru, ← htw] at hjZ
    have hsub : (((P - 1 : ℕ) : ℤ)) = (P : ℤ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hmod : (2 * (n : ℤ) + 1 - 2 * (((1 : ℕ) : ℤ) + 1)) = ((p ^ k : ℕ) : ℤ) := by
      push_cast; linarith
    rw [hmod]
    have e1 : R - (((1 : ℕ) : ℤ) + 1) = (r : ℤ) := by rw [hrR]; push_cast; ring
    have e2 : (P : ℤ) + 1 - (((1 : ℕ) : ℤ) + 1) = ((P - 1 : ℕ) : ℤ) := by rw [hsub]; push_cast; ring
    rw [e1, e2]
    push_cast at hjZ ⊢
    exact hjZ
  · intro R hR R' hR' he
    simp only [goodSet, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hR hR'
    push_cast at hR hR'
    have a1 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ R - 2 by omega)
    have a2 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ R' - 2 by omega)
    simp only at he
    have : R - 2 = R' - 2 := by rw [← a1, ← a2, he]
    omega

/-- **Ferudun's conjecture on the family `2 n - 3 = p ^ k`.** -/
theorem conj_of_two_mul_sub_three_eq_prime_pow (hp : Good p) (n k T : ℕ)
    (hk : 2 * n = p ^ k + 3) (h : a n = some T) : n ^ 2 ≤ T + 5 * n := by
  apply conj_of_level2 n T h
  rcases Nat.eq_zero_or_pos (Nat.log 2 n) with h0 | hK
  · rw [h0, mul_zero]; exact Nat.zero_le _
  have hl := hp.good2_card n k hk hK
  have hlt : Nat.log 2 n < p ^ (Nat.log p (Nat.log 2 n) + 1) :=
    Nat.lt_pow_succ_log_self hp.prime.one_lt _
  calc (goodSet n 2).card * Nat.log 2 n
      ≤ ((2 * n - 4) / p ^ (Nat.log p (Nat.log 2 n) + 1)) * p ^ (Nat.log p (Nat.log 2 n) + 1) :=
        Nat.mul_le_mul hl hlt.le
    _ ≤ 2 * n - 4 := Nat.div_mul_le_self _ _
    _ ≤ 2 * n := by omega

/-- All three prime-power families for the twelve primes below 100 with primitive root `2`:
`a n ≥ n² - 5 n` whenever `2 n + 1`, `2 n - 1` or `2 n - 3` is a power of one of them. -/
theorem conj_small_prime_pow_families (p n k T : ℕ)
    (hp : p ∈ ({3, 5, 11, 13, 19, 29, 37, 53, 59, 61, 67, 83} : Finset ℕ))
    (hk : 2 * n + 1 = p ^ k ∨ 2 * n = p ^ k + 1 ∨ 2 * n = p ^ k + 3) (h : a n = some T) :
    n ^ 2 ≤ T + 5 * n := by
  have hg : Good p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [good_3, good_5, good_11, good_13, good_19, good_29, good_37, good_53, good_59,
      good_61, good_67, good_83]
  rcases hk with hk | hk | hk
  · exact conj_of_two_mul_add_one_eq_prime_pow hg n k T hk h
  · exact conj_of_two_mul_sub_one_eq_prime_pow hg n k T hk h
  · exact conj_of_two_mul_sub_three_eq_prime_pow hg n k T hk h

end OeisA399658.PrimePow
