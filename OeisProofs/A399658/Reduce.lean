import OeisProofs.A399658.Log

/-!
# Reformulations of the open bound `a n ≥ n² - 5 n`

With `badSet n i` the level-`i` bad coordinates of `Upper.lean` and
`goodSet n i` the remaining coordinates of the level-`i` range `[i + 1, 2 n - i]`,
the exact formula of `Exact.lean` gives `n (n + 1) - a n = ∑_{i<n} #goodSet n i`.
Since levels `0, 1, 2` have ranges of sizes `2 n`, `2 n - 2`, `2 n - 4`:

* `conj_iff`: for `n ≥ 3`, `n² ≤ a n + 5 n` iff
  `∑_{3 ≤ i < n} #goodSet n i ≤ #badSet n 0 + #badSet n 1 + #badSet n 2 + 6`;
* `conj_of_no_deep`: if no coordinate is good at level 3 (the author's local conjecture at
  `n`), the bound holds at `n`;
* `conj_of_few_deep`: if `#goodSet n 3 · (log₂ n - 2) ≤ #badSet n 0 + #badSet n 1 +
  #badSet n 2 + 6`, the bound holds at `n`.
-/

namespace OeisA399658

open scoped Classical in
noncomputable def goodSet (n i : ℕ) : Finset ℤ :=
  (Finset.Icc ((i : ℤ) + 1) (2 * n - i)).filter fun R => ¬ Bad n i R

theorem good_add_bad (n i : ℕ) (hi : i ≤ n) :
    (goodSet n i).card + (badSet n i).card = 2 * n - 2 * i := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc ((i : ℤ) + 1) (2 * n - i)) (fun R => Bad n i R)
  rw [Int.card_Icc] at h
  have e1 : (badSet n i).card =
      ((Finset.Icc ((i : ℤ) + 1) (2 * n - i)).filter fun R => Bad n i R).card := rfl
  have e2 : (goodSet n i).card =
      ((Finset.Icc ((i : ℤ) + 1) (2 * n - i)).filter fun R => ¬ Bad n i R).card := rfl
  omega

theorem goodSet_sub (n i : ℕ) (h3 : 3 ≤ i) : goodSet n i ⊆ goodSet n 3 := by
  classical
  intro R hR
  simp only [goodSet, Finset.mem_filter, Finset.mem_Icc] at hR ⊢
  obtain ⟨⟨h1, h2⟩, hb⟩ := hR
  refine ⟨⟨by push_cast at h1 ⊢; omega, by push_cast at h2 ⊢; omega⟩, fun hb3 => hb ?_⟩
  exact bad_mono n 3 i R hb3 h3 h1 h2

theorem goodSet_empty (n i : ℕ) (hi : i < n) (hbig : n < 2 ^ i) : goodSet n i = ∅ := by
  classical
  ext R
  simp only [goodSet, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false,
    not_and, not_not]
  intro h1
  exact bad_of_large n i hi hbig R h1.1 h1.2

/-- `n (n + 1) = a n + ∑_{i<n} #goodSet n i`. -/
theorem deficit_eq (n T : ℕ) (h : a n = some T) :
    n * (n + 1) = T + ∑ i ∈ Finset.range n, (goodSet n i).card := by
  have hT := return_time_exact n T h
  have hs : ∀ i ∈ Finset.range n, (goodSet n i).card + (badSet n i).card = 2 * n - 2 * i :=
    fun i hi => good_add_bad n i (Finset.mem_range.1 hi).le
  have h1 := Finset.sum_congr rfl hs
  rw [Finset.sum_add_distrib] at h1
  have h3 := sum_full n n le_rfl
  have h4 : n * (n + 1) = n * n + n := by ring
  have h5 : 2 * n * n = n * n + n * n := by ring
  omega

/-- **Exact reformulation of the open bound.** For `n ≥ 3`, `a n ≥ n² - 5 n` holds exactly when
the good coordinates at levels `≥ 3` are at most the bad coordinates at levels `0, 1, 2`
plus `6`. -/
theorem conj_iff (n T : ℕ) (hn : 3 ≤ n) (h : a n = some T) :
    n ^ 2 ≤ T + 5 * n ↔
      ∑ i ∈ Finset.Ico 3 n, (goodSet n i).card ≤
        (badSet n 0).card + (badSet n 1).card + (badSet n 2).card + 6 := by
  have hd := deficit_eq n T h
  rw [← Finset.sum_range_add_sum_Ico _ hn] at hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hd
  have g0 := good_add_bad n 0 (by omega)
  have g1 := good_add_bad n 1 (by omega)
  have g2 := good_add_bad n 2 (by omega)
  have e : n ^ 2 = n * n := sq n
  have h4 : n * (n + 1) = n * n + n := by ring
  constructor <;> intro H <;> omega

/-- The author's local route: if every coordinate of the level-3 range is bad at level 3
(no site keeps four unused exits), then `a n ≥ n² - 5 n`. -/
theorem conj_of_no_deep (n T : ℕ) (h : a n = some T)
    (hloc : ∀ R : ℤ, 4 ≤ R → R ≤ 2 * n - 3 → Bad n 3 R) : n ^ 2 ≤ T + 5 * n := by
  rcases (show n < 3 ∨ 3 ≤ n by omega) with hs | hn
  · obtain ⟨-, -, hle⟩ := a_spec h
    have hd := deficit_eq n T h
    have : ∀ i ∈ Finset.range n, (goodSet n i).card ≤ 2 * n := fun i hi => by
      have := good_add_bad n i (Finset.mem_range.1 hi).le; omega
    have hs2 := Finset.sum_le_sum this
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs2
    interval_cases n <;> nlinarith
  refine (conj_iff n T hn h).2 ?_
  have : ∀ i ∈ Finset.Ico 3 n, (goodSet n i).card = 0 := by
    intro i hi
    have hsub := goodSet_sub n i (Finset.mem_Ico.1 hi).1
    have h3 : goodSet n 3 = ∅ := by
      classical
      ext R
      simp only [goodSet, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false,
        not_and, not_not]
      intro h1
      exact hloc R (by push_cast at h1; omega) (by push_cast at h1; omega)
    rw [h3] at hsub
    exact Finset.card_eq_zero.2 (Finset.subset_empty.1 hsub)
  rw [Finset.sum_eq_zero this]
  omega

/-- A sufficient condition with depth: few level-3 good coordinates. -/
theorem conj_of_few_deep (n T : ℕ) (hn : 3 ≤ n) (h : a n = some T)
    (hfew : (goodSet n 3).card * (Nat.log 2 n - 2) ≤
      (badSet n 0).card + (badSet n 1).card + (badSet n 2).card + 6) :
    n ^ 2 ≤ T + 5 * n := by
  refine (conj_iff n T hn h).2 (le_trans ?_ hfew)
  have hpt : ∀ i ∈ Finset.Ico 3 n, (goodSet n i).card ≤
      if i < Nat.log 2 n + 1 then (goodSet n 3).card else 0 := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    split_ifs with hL
    · exact Finset.card_le_card (goodSet_sub n i hi.1)
    · have hbig : n < 2 ^ i :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) n)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [goodSet_empty n i hi.2 hbig]; simp
  refine le_trans (Finset.sum_le_sum hpt) ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  apply Nat.mul_le_mul_left
  calc ((Finset.Ico 3 n).filter fun i => i < Nat.log 2 n + 1).card
      ≤ (Finset.Ico 3 (Nat.log 2 n + 1)).card := Finset.card_le_card (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢; omega)
    _ = Nat.log 2 n - 2 := by rw [Nat.card_Ico]; omega

end OeisA399658

#print axioms OeisA399658.deficit_eq
#print axioms OeisA399658.conj_iff
#print axioms OeisA399658.conj_of_no_deep
#print axioms OeisA399658.conj_of_few_deep
