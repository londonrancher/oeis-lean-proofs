import OeisProofs.A399658.Reduce

/-!
# A level-1 sufficient condition for `a n ≥ n² - 5 n`

* `deficit_level1`: `n (n + 1) ≤ a n + #goodSet n 0 + #goodSet n 1 · log₂ n`.
* `conj_of_level1`: if `#goodSet n 1 · log₂ n ≤ 4 n`, then `n² ≤ a n + 5 n`.
* `good1_card_le_cover`: if every `r ∈ [1, 2n-2]` with `gcd(r, 2n-1) ≤ G` lies in the
  `⟨2⟩`-orbit (mod `2n-1`) of some `s ∈ [1, 2n-2]` with `s + 1` a power of `2` mod `2n+1`,
  then `#goodSet n 1 ≤ #{r ∈ (0, 2n-2] : G < gcd(r, 2n-1)}`.
* `gcd_large_card_le`: `#{r ∈ (0, K] : G < gcd(r, M)} ≤ #{d ∣ M : G < d} · (K / (G + 1))`.
* `conj_of_cover`: the two combined: a purely arithmetic sufficient condition.
-/

namespace OeisA399658

theorem goodSet_sub_one (n i : ℕ) (h1 : 1 ≤ i) : goodSet n i ⊆ goodSet n 1 := by
  classical
  intro R hR
  simp only [goodSet, Finset.mem_filter, Finset.mem_Icc] at hR ⊢
  obtain ⟨⟨h1', h2⟩, hb⟩ := hR
  refine ⟨⟨by push_cast at h1' ⊢; omega, by push_cast at h2 ⊢; omega⟩, fun hb1 => hb ?_⟩
  exact bad_mono n 1 i R hb1 h1 h1' h2

/-- Deficit split at level 1: every level `i ≥ 1` contributes at most `#goodSet n 1`, and only
levels `i ≤ log₂ n` contribute at all. -/
theorem deficit_level1 (n T : ℕ) (h : a n = some T) :
    n * (n + 1) ≤ T + (goodSet n 0).card + (goodSet n 1).card * Nat.log 2 n := by
  have hd := deficit_eq n T h
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp at hd ⊢
  rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ n by omega)] at hd
  simp only [Finset.sum_range_one] at hd
  have hpt : ∀ i ∈ Finset.Ico 1 n, (goodSet n i).card ≤
      if i < Nat.log 2 n + 1 then (goodSet n 1).card else 0 := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    split_ifs with hL
    · exact Finset.card_le_card (goodSet_sub_one n i hi.1)
    · have hbig : n < 2 ^ i :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) n)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [goodSet_empty n i hi.2 hbig]; simp
  have hs := Finset.sum_le_sum hpt
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at hs
  have hc : ((Finset.Ico 1 n).filter fun i => i < Nat.log 2 n + 1).card ≤ Nat.log 2 n :=
    calc ((Finset.Ico 1 n).filter fun i => i < Nat.log 2 n + 1).card
        ≤ (Finset.Ico 1 (Nat.log 2 n + 1)).card := Finset.card_le_card (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢; omega)
      _ = Nat.log 2 n := by rw [Nat.card_Ico]; omega
  have hm := Nat.mul_le_mul_right (goodSet n 1).card hc
  rw [mul_comm (Nat.log 2 n)] at hm
  omega

/-- **Level-1 sufficient condition.** If `#goodSet n 1 · log₂ n ≤ 4 n` then `a n ≥ n² - 5 n`. -/
theorem conj_of_level1 (n T : ℕ) (h : a n = some T)
    (hG : (goodSet n 1).card * Nat.log 2 n ≤ 4 * n) : n ^ 2 ≤ T + 5 * n := by
  have hd := deficit_level1 n T h
  have g0 := good_add_bad n 0 (Nat.zero_le n)
  have e : n ^ 2 = n * n := sq n
  have h4 : n * (n + 1) = n * n + n := by ring
  omega

/-- **Orbit-covering criterion for level 1.** -/
theorem good1_card_le_cover (n G : ℕ)
    (hcov : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * n - 2 → Nat.gcd r (2 * n - 1) ≤ G →
      ∃ s j k : ℕ, 1 ≤ s ∧ s ≤ 2 * n - 2 ∧ ((s : ℤ) + 1 ≡ 2 ^ k [ZMOD (2 * (n : ℤ) + 1)]) ∧
        ((r : ℤ) ≡ 2 ^ j * s [ZMOD (2 * (n : ℤ) - 1)])) :
    (goodSet n 1).card ≤
      ((Finset.Ioc 0 (2 * n - 2)).filter fun r => G < Nat.gcd r (2 * n - 1)).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun R => (R - 1).toNat) ?_ ?_
  · intro R hR
    simp only [goodSet, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hR
    obtain ⟨⟨h1, h2⟩, hb⟩ := hR
    push_cast at h1 h2
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_contra hg
    push Not at hg
    obtain ⟨s, j, k, hs1, hs2, hk, hj⟩ := hcov (R - 1).toNat (by omega) (by omega) hg
    apply hb
    rw [bad_succ_iff]
    refine ⟨j, (s : ℤ) + 1, by push_cast; omega, by push_cast; omega, ⟨k, hk⟩, ?_⟩
    have hr : (((R - 1).toNat : ℕ) : ℤ) = R - 1 := Int.toNat_of_nonneg (by omega)
    rw [hr] at hj
    push_cast
    have hm : (2 * (n : ℤ) + 1 - 2) = 2 * (n : ℤ) - 1 := by ring
    rw [hm, add_sub_cancel_right]
    exact hj
  · intro R hR R' hR' he
    simp only [goodSet, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hR hR'
    push_cast at hR hR'
    have : (R - 1) = (R' - 1) := by
      have a1 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ R - 1 by omega)
      have a2 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ R' - 1 by omega)
      simp only at he
      rw [← a1, ← a2, he]
    omega

/-- Few `r` have a large common factor with `M`. -/
theorem gcd_large_card_le (K M G : ℕ) (hM : 0 < M) :
    ((Finset.Ioc 0 K).filter fun r => G < Nat.gcd r M).card ≤
      ((Nat.divisors M).filter fun d => G < d).card * (K / (G + 1)) := by
  classical
  have hsub : ((Finset.Ioc 0 K).filter fun r => G < Nat.gcd r M) ⊆
      ((Nat.divisors M).filter fun d => G < d).biUnion
        (fun d => (Finset.Ioc 0 K).filter fun r => d ∣ r) := by
    intro r hr
    simp only [Finset.mem_filter] at hr
    simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨Nat.gcd r M, ⟨⟨Nat.gcd_dvd_right r M, hM.ne'⟩, hr.2⟩, hr.1, Nat.gcd_dvd_left r M⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun d hd => ?_
  simp only [Finset.mem_filter] at hd
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  exact Nat.div_le_div_left (by omega) (by omega)

/-- **Arithmetic sufficient condition for the bound at `n`.** If every `r ∈ [1, 2n-2]` with
`gcd(r, 2n-1) ≤ G` is a power-of-two multiple (mod `2n-1`) of some `s` with `s + 1` a power of `2`
mod `2n+1`, and `#{d ∣ 2n-1 : d > G} · ⌊(2n-2)/(G+1)⌋ · log₂ n ≤ 4 n`, then `a n ≥ n² - 5 n`. -/
theorem conj_of_cover (n T G : ℕ) (hn : 1 ≤ n) (h : a n = some T)
    (hcov : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * n - 2 → Nat.gcd r (2 * n - 1) ≤ G →
      ∃ s j k : ℕ, 1 ≤ s ∧ s ≤ 2 * n - 2 ∧ ((s : ℤ) + 1 ≡ 2 ^ k [ZMOD (2 * (n : ℤ) + 1)]) ∧
        ((r : ℤ) ≡ 2 ^ j * s [ZMOD (2 * (n : ℤ) - 1)]))
    (hsmall : ((Nat.divisors (2 * n - 1)).filter fun d => G < d).card * ((2 * n - 2) / (G + 1))
      * Nat.log 2 n ≤ 4 * n) :
    n ^ 2 ≤ T + 5 * n := by
  refine conj_of_level1 n T h (le_trans ?_ hsmall)
  apply Nat.mul_le_mul_right
  exact (good1_card_le_cover n G hcov).trans (gcd_large_card_le _ _ _ (by omega))

end OeisA399658

namespace OeisA399658

/-- If no coordinate is good at level 1, the return time is exactly `n² - n + #badSet n 0`. -/
theorem a_eq_of_good1_empty (n T : ℕ) (hn : 1 ≤ n) (h : a n = some T)
    (h1 : goodSet n 1 = ∅) : T + n = n ^ 2 + (badSet n 0).card := by
  have hd := deficit_eq n T h
  rw [← Finset.sum_range_add_sum_Ico _ hn] at hd
  simp only [Finset.sum_range_one] at hd
  have hz : ∀ i ∈ Finset.Ico 1 n, (goodSet n i).card = 0 := fun i hi => by
    have := Finset.card_le_card (goodSet_sub_one n i (Finset.mem_Ico.1 hi).1)
    rw [h1, Finset.card_empty] at this; omega
  rw [Finset.sum_eq_zero hz] at hd
  have g0 := good_add_bad n 0 (Nat.zero_le n)
  have e : n ^ 2 = n * n := sq n
  have h4 : n * (n + 1) = n * n + n := by ring
  omega

/-- **Every residue mod `2n - 1` a power of two** (for `n ≥ 2`, i.e. `2n - 1` prime with primitive
root `2`): then `a n = n² - n + #badSet n 0`; in particular `a n ≥ n² - 5 n`. -/
theorem a_eq_of_pow_two_mod_pred (n T : ℕ) (hn : 1 ≤ n) (h : a n = some T)
    (hall : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * n - 2 → ∃ j : ℕ, (r : ℤ) ≡ 2 ^ j [ZMOD (2 * (n : ℤ) - 1)]) :
    T + n = n ^ 2 + (badSet n 0).card := by
  classical
  apply a_eq_of_good1_empty n T hn h
  have hc := good1_card_le_cover n (2 * n) (fun r hr1 hr2 _ => by
    obtain ⟨j, hj⟩ := hall r hr1 hr2
    exact ⟨1, j, 1, le_rfl, by omega, by push_cast; exact Int.ModEq.refl _, by simpa using hj⟩)
  have he : ((Finset.Ioc 0 (2 * n - 2)).filter fun r => 2 * n < Nat.gcd r (2 * n - 1)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro r _ hlt
    have := Nat.gcd_le_right (m := r) (n := 2 * n - 1) (show 0 < 2 * n - 1 by omega)
    omega
  rw [he, Finset.card_empty] at hc
  exact Finset.card_eq_zero.1 (Nat.le_zero.1 hc)

theorem conj_of_pow_two_mod_pred (n T : ℕ) (hn : 1 ≤ n) (h : a n = some T)
    (hall : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * n - 2 → ∃ j : ℕ, (r : ℤ) ≡ 2 ^ j [ZMOD (2 * (n : ℤ) - 1)]) :
    n ^ 2 ≤ T + 5 * n := by
  have := a_eq_of_pow_two_mod_pred n T hn h hall
  omega

end OeisA399658

#print axioms OeisA399658.deficit_level1
#print axioms OeisA399658.conj_of_level1
#print axioms OeisA399658.good1_card_le_cover
#print axioms OeisA399658.gcd_large_card_le
#print axioms OeisA399658.conj_of_cover
#print axioms OeisA399658.a_eq_of_good1_empty
#print axioms OeisA399658.a_eq_of_pow_two_mod_pred
#print axioms OeisA399658.conj_of_pow_two_mod_pred
