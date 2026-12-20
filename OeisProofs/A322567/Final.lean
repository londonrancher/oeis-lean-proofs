import OeisProofs.A322567.Main
import OeisProofs.A322567.S6_2.Main
import OeisProofs.A322567.S1_5.Main
import OeisProofs.A322567.S5_0.Main
import OeisProofs.A322567.S1_9.Main
import OeisProofs.A322567.S6_1.Main
import OeisProofs.A322567.S1_1.Main

/-!
# A322567: Blomberg's highway formula, and the seven onsets

OEIS A322567, FORMULA: "a(n+39) = a(n)+13 for n > 66285". COMMENTS (Lars Blomberg): "At n=66285
the ant starts a highway along the SE diagonal"; other starting positions give other terms, but
all of them eventually enter the highway `a(n+39) = a(n) + 13`, at generations
3328, 25256, 66285, 177723, 255119, 354465, 415327 (the page does not say which start gives which
generation).

* `a322567_formula`, `a322567_sharp`: the formula for `n > 66285`, failing at `n = 66285`.
* For starting states `st t d` (tile type `t`, entry direction `d`; all 28 combinations in the
  program's table were simulated externally and fall into 7 classes of 4 with the same onset),
  one representative per onset: `onset_formula_t_d` gives `b t d (n + 39) = b t d n + 13` for all
  `n > g`, and `onset_sharp_t_d` shows that this fails at `n = g`, for
  `(t, d, g)` = `(6, 2, 3328)`, `(1, 5, 25256)`, `(6, 0, 66285)`, `(5, 0, 177723)`,
  `(1, 9, 255119)`, `(6, 1, 354465)`, `(1, 1, 415327)`.
  So each of Blomberg's seven generations is exactly (sharply) the onset of the highway for some
  starting tile.
-/

namespace OeisA322567

open Tiling

/-- The number of black tiles after `n` moves from the start `st t d`. -/
def b (t d n : ℕ) : ℕ := (run tr (st t d) n).blk.card

theorem a_S (n : ℕ) : a322567 n = (S n).blk.card := rfl

theorem a322567_formula (n : ℕ) (hn : 66285 < n) : a322567 (n + 39) = a322567 n + 13 := by
  rw [a_S, a_S]; exact formula_core n (by omega)

theorem a322567_sharp : a322567 66285 = 1845 ∧ a322567 66324 = 1856 ∧
    a322567 (66285 + 39) ≠ a322567 66285 + 13 := by
  have h := sharp_core
  rw [show 66285 + 39 = 66324 from rfl] at h
  rw [show 66285 + 39 = 66324 from rfl, a_S, a_S]
  exact h

theorem b_6_2 (n : ℕ) : b 6 2 n = (S6_2.S n).blk.card := rfl

/-- Start `st 6 2`: the highway formula holds for all `n > 3328`. -/
theorem onset_formula_6_2 (n : ℕ) (hn : 3328 < n) :
    b 6 2 (n + 39) = b 6 2 n + 13 := by
  rw [b_6_2, b_6_2]; exact S6_2.formula_core n (by omega)

/-- Start `st 6 2`: the formula fails at `n = 3328`. -/
theorem onset_sharp_6_2 : b 6 2 3328 = 512 ∧ b 6 2 3367 = 523 ∧
    b 6 2 (3328 + 39) ≠ b 6 2 3328 + 13 := by
  have h := S6_2.sharp_core
  rw [show 3328 + 39 = 3367 from rfl] at h
  rw [show 3328 + 39 = 3367 from rfl, b_6_2, b_6_2]
  exact h

theorem b_1_5 (n : ℕ) : b 1 5 n = (S1_5.S n).blk.card := rfl

/-- Start `st 1 5`: the highway formula holds for all `n > 25256`. -/
theorem onset_formula_1_5 (n : ℕ) (hn : 25256 < n) :
    b 1 5 (n + 39) = b 1 5 n + 13 := by
  rw [b_1_5, b_1_5]; exact S1_5.formula_core n (by omega)

/-- Start `st 1 5`: the formula fails at `n = 25256`. -/
theorem onset_sharp_1_5 : b 1 5 25256 = 1286 ∧ b 1 5 25295 = 1297 ∧
    b 1 5 (25256 + 39) ≠ b 1 5 25256 + 13 := by
  have h := S1_5.sharp_core
  rw [show 25256 + 39 = 25295 from rfl] at h
  rw [show 25256 + 39 = 25295 from rfl, b_1_5, b_1_5]
  exact h

theorem b_6_0 (n : ℕ) : b 6 0 n = (S n).blk.card := rfl

/-- Start `st 6 0`: the highway formula holds for all `n > 66285`. -/
theorem onset_formula_6_0 (n : ℕ) (hn : 66285 < n) :
    b 6 0 (n + 39) = b 6 0 n + 13 := by
  rw [b_6_0, b_6_0]; exact formula_core n (by omega)

/-- Start `st 6 0`: the formula fails at `n = 66285`. -/
theorem onset_sharp_6_0 : b 6 0 66285 = 1845 ∧ b 6 0 66324 = 1856 ∧
    b 6 0 (66285 + 39) ≠ b 6 0 66285 + 13 := by
  have h := sharp_core
  rw [show 66285 + 39 = 66324 from rfl] at h
  rw [show 66285 + 39 = 66324 from rfl, b_6_0, b_6_0]
  exact h

theorem b_5_0 (n : ℕ) : b 5 0 n = (S5_0.S n).blk.card := rfl

/-- Start `st 5 0`: the highway formula holds for all `n > 177723`. -/
theorem onset_formula_5_0 (n : ℕ) (hn : 177723 < n) :
    b 5 0 (n + 39) = b 5 0 n + 13 := by
  rw [b_5_0, b_5_0]; exact S5_0.formula_core n (by omega)

/-- Start `st 5 0`: the formula fails at `n = 177723`. -/
theorem onset_sharp_5_0 : b 5 0 177723 = 4491 ∧ b 5 0 177762 = 4502 ∧
    b 5 0 (177723 + 39) ≠ b 5 0 177723 + 13 := by
  have h := S5_0.sharp_core
  rw [show 177723 + 39 = 177762 from rfl] at h
  rw [show 177723 + 39 = 177762 from rfl, b_5_0, b_5_0]
  exact h

theorem b_1_9 (n : ℕ) : b 1 9 n = (S1_9.S n).blk.card := rfl

/-- Start `st 1 9`: the highway formula holds for all `n > 255119`. -/
theorem onset_formula_1_9 (n : ℕ) (hn : 255119 < n) :
    b 1 9 (n + 39) = b 1 9 n + 13 := by
  rw [b_1_9, b_1_9]; exact S1_9.formula_core n (by omega)

/-- Start `st 1 9`: the formula fails at `n = 255119`. -/
theorem onset_sharp_1_9 : b 1 9 255119 = 4249 ∧ b 1 9 255158 = 4260 ∧
    b 1 9 (255119 + 39) ≠ b 1 9 255119 + 13 := by
  have h := S1_9.sharp_core
  rw [show 255119 + 39 = 255158 from rfl] at h
  rw [show 255119 + 39 = 255158 from rfl, b_1_9, b_1_9]
  exact h

theorem b_6_1 (n : ℕ) : b 6 1 n = (S6_1.S n).blk.card := rfl

/-- Start `st 6 1`: the highway formula holds for all `n > 354465`. -/
theorem onset_formula_6_1 (n : ℕ) (hn : 354465 < n) :
    b 6 1 (n + 39) = b 6 1 n + 13 := by
  rw [b_6_1, b_6_1]; exact S6_1.formula_core n (by omega)

/-- Start `st 6 1`: the formula fails at `n = 354465`. -/
theorem onset_sharp_6_1 : b 6 1 354465 = 3071 ∧ b 6 1 354504 = 3082 ∧
    b 6 1 (354465 + 39) ≠ b 6 1 354465 + 13 := by
  have h := S6_1.sharp_core
  rw [show 354465 + 39 = 354504 from rfl] at h
  rw [show 354465 + 39 = 354504 from rfl, b_6_1, b_6_1]
  exact h

theorem b_1_1 (n : ℕ) : b 1 1 n = (S1_1.S n).blk.card := rfl

/-- Start `st 1 1`: the highway formula holds for all `n > 415327`. -/
theorem onset_formula_1_1 (n : ℕ) (hn : 415327 < n) :
    b 1 1 (n + 39) = b 1 1 n + 13 := by
  rw [b_1_1, b_1_1]; exact S1_1.formula_core n (by omega)

/-- Start `st 1 1`: the formula fails at `n = 415327`. -/
theorem onset_sharp_1_1 : b 1 1 415327 = 5325 ∧ b 1 1 415366 = 5336 ∧
    b 1 1 (415327 + 39) ≠ b 1 1 415327 + 13 := by
  have h := S1_1.sharp_core
  rw [show 415327 + 39 = 415366 from rfl] at h
  rw [show 415327 + 39 = 415366 from rfl, b_1_1, b_1_1]
  exact h

end OeisA322567
