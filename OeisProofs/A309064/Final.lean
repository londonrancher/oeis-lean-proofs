import OeisProofs.A309064.Main

/-!
# A309064: Blomberg's highway formula

OEIS A309064, FORMULA (Lars Blomberg, Aug 15 2019): "a(n+1025) = a(n) + 25 for n > 96420".

* `a309064_formula`: the formula for all `n > 96420`;
* `a309064_sharp`: it fails at `n = 96420` (`a(96420) = 694`, `a(97445) = 717`), so the bound
  is sharp.
-/

namespace OeisA309064

theorem a_S (n : ℕ) : a309064 n = (S n).blk.card := rfl

theorem a309064_formula (n : ℕ) (hn : 96420 < n) : a309064 (n + 1025) = a309064 n + 25 := by
  rw [a_S, a_S]; exact formula_core n (by omega)

theorem a309064_sharp : a309064 96420 = 694 ∧ a309064 97445 = 717 ∧
    a309064 (96420 + 1025) ≠ a309064 96420 + 25 := by
  have h := sharp_core
  rw [show 96420 + 1025 = 97445 from rfl] at h
  rw [show 96420 + 1025 = 97445 from rfl, a_S, a_S]
  exact h

end OeisA309064
