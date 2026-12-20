import OeisProofs.A399658.Upper

/-!
# A Lean-checked near miss at `n = 7949190205` (Alper Ferudun's example)

At `n = 7949190205` the orders of `2` modulo `2 n + 1`, `2 n - 1`, `2 n - 3` are
`24150`, `180` and `2100`.  The upper-bound family of `Upper.lean` with `k = 3` gives
`a n + 6 n - 6 ≤ n (n + 1) + 24150 + 24150·180 + 24150·180·2100`, that is
`a n ≤ n² - 3.85 n` (more precisely `n (n+1) - a n ≥ 6 n - 9133071156`).
The largest ratio `(n (n+1) - a n) / n` seen in exhaustive computation for `n ≤ 660000` was
about `4.13`; here it is at least `4.85` (and `5.239` by an exact computation outside Lean).
-/

namespace OeisA399658

theorem nearmiss_ord : (2 ^ 24150 % 15898380411 = 1) ∧ (2 ^ 180 % 15898380409 = 1) ∧
    (2 ^ 2100 % 15898380407 = 1) := by decide +kernel

theorem near_miss (t : ℕ) (h : a 7949190205 = some t) :
    (t : ℤ) + (6 * 7949190205 - 6) ≤
      7949190205 * (7949190205 + 1) + (24150 + 24150 * 180 + 24150 * 180 * 2100) := by
  obtain ⟨o0, o1, o2⟩ := nearmiss_ord
  let L : ℕ → ℕ := fun i => if i = 0 then 24150 else if i = 1 then 180 else 2100
  have hL : ∀ i, i < 3 → 0 < L i ∧
      (2 : ℤ) ^ (L i) ≡ 1 [ZMOD (2 * ((7949190205 : ℕ) : ℤ) + 1 - 2 * i)] := by
    intro i hi
    interval_cases i
    · refine ⟨by simp [L], ?_⟩
      have := Int.natCast_modEq_iff.2 (show 2 ^ 24150 ≡ 1 [MOD 15898380411] from o0)
      push_cast at this
      simpa [L] using this
    · refine ⟨by simp [L], ?_⟩
      have := Int.natCast_modEq_iff.2 (show 2 ^ 180 ≡ 1 [MOD 15898380409] from o1)
      push_cast at this
      simpa [L] using this
    · refine ⟨by simp [L], ?_⟩
      have := Int.natCast_modEq_iff.2 (show 2 ^ 2100 ≡ 1 [MOD 15898380407] from o2)
      push_cast at this
      simpa [L] using this
  have hb := return_time_upper_bound 7949190205 3 t L (by norm_num) hL h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, L] at hb
  norm_num at hb ⊢
  linarith

end OeisA399658

#print axioms OeisA399658.near_miss
