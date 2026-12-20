import OeisProofs.A325631.Main

/-!
# A325631: Jinyuan Wang's highway formula

OEIS A325631, FORMULA (Jinyuan Wang, Jul 15 2025): "a(n) = a(n-51) + 11 for n >= 1159".

* `a325631_formula`: the formula for all `n ≥ 1159`;
* `a325631_sharp`: it fails at `n = 1158` (`a(1107) = 129`, `a(1158) = 138`), so 1159 is sharp.
-/

namespace OeisA325631

theorem a_S (n : ℕ) : a325631 n = (S n).blk.card := rfl

theorem a325631_formula (n : ℕ) (hn : 1159 ≤ n) : a325631 n = a325631 (n - 51) + 11 := by
  have := formula_core (n - 51) (by omega)
  rw [show n - 51 + 51 = n by omega] at this
  rw [a_S, a_S, this]

theorem a325631_sharp : a325631 1107 = 129 ∧ a325631 1158 = 138 ∧
    a325631 1158 ≠ a325631 (1158 - 51) + 11 := by
  have h := sharp_core
  rw [show 1107 + 51 = 1158 from rfl] at h
  simp only [a_S, show 1158 - 51 = 1107 from rfl]
  exact h

end OeisA325631
