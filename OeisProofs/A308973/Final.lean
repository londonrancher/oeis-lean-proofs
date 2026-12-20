import OeisProofs.A308973.Main

/-!
# A308973: Sigrist's highway formula

OEIS A308973, FORMULA (Rémy Sigrist, Jul 21 2019): "a(n + 12) = a(n) + 6 for any n >= 34".

`a308973` is defined from the literal transcription of Sigrist's PARI program (`Defs.lean`).
* `a308973_formula`: the formula for all `n ≥ 34`;
* `a308973_sharp`: it fails at `n = 33` (`a(33) = 17`, `a(45) = 21`), so 34 is sharp.
-/

namespace OeisA308973

theorem a308973_formula (n : ℕ) (hn : 34 ≤ n) : a308973 (n + 12) = a308973 n + 6 := by
  rw [a308973_eq, a308973_eq]
  exact formula_core n hn

theorem a308973_sharp : a308973 33 = 17 ∧ a308973 45 = 21 ∧ a308973 (33 + 12) ≠ a308973 33 + 6 := by
  simp only [a308973_eq]
  exact sharp_core

end OeisA308973
