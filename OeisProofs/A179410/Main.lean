import OeisProofs.Torus8.P9
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Nat.Even

/-!
# A179410 on the 8 × 8 torus

OEIS A179410: number of columns with alive cells in the A179409 cycle. Comment: mean 5.5 over the period of 24.

The initial pattern (EXAMPLE of A179409, generation 0) has the six live cells (row, col)
`(2,2), (3,1), (3,4), (4,2), (4,5), (5,4)` on the 8 × 8 torus (`OeisProofs/Torus8/P9.lean`);
these cells are not connected, so the pattern is not itself a hexomino.
Its evolution has exact period 48 (`periodP9`, `leastP9`), and generations 24–47 are generations
0–23 reflected by `c ↦ 6 - c`, the pattern's own vertical axis (`mirrorP9`).
-/

namespace OeisA179410

open Torus8

/-- A179410: the number of columns containing a live cell at generation `n`. -/
def a (n : ℕ) : ℕ := ncols (trun P9 n)

/-- The DATA of the OEIS entry, `a(0..71)`. -/
def DATA : List ℕ := [4, 5, 3, 3, 5, 5, 7, 6, 7, 8, 7, 7, 7, 4, 7, 5, 6, 6, 5, 5, 5, 5, 7, 3, 4, 5, 3, 3, 5, 5, 7, 6, 7, 8, 7, 7, 7, 4, 7, 5, 6, 6, 5, 5, 5, 5, 7, 3, 4, 5, 3, 3, 5, 5, 7, 6, 7, 8, 7, 7, 7, 4, 7, 5, 6, 6, 5, 5, 5, 5, 7, 3]

/-- One full period of the configuration (48 values). -/
def VALS : List ℕ := [4, 5, 3, 3, 5, 5, 7, 6, 7, 8, 7, 7, 7, 4, 7, 5, 6, 6, 5, 5, 5, 5, 7, 3, 4, 5, 3, 3, 5, 5, 7, 6, 7, 8, 7, 7, 7, 4, 7, 5, 6, 6, 5, 5, 5, 5, 7, 3]

theorem vals_chk : seqChk colsB VALS BP9 = true ∧ seqChk colsB DATA BP9 = true := by
  decide +kernel

theorem vals_len : VALS.length = 48 := by decide +kernel
theorem data_len : DATA.length = 72 := by decide +kernel

theorem vals (i : ℕ) (hi : i < 48) : a i = VALS.getD i 0 := by
  rw [a, cols_rep (rep_brun repP9 i)]
  exact seqChk_spec _ VALS _ vals_chk.1 i (by rw [vals_len]; exact hi)

theorem a_values : ∀ i, i < 72 → a i = DATA.getD i 0 := by
  intro i hi
  rw [a, cols_rep (rep_brun repP9 i)]
  exact seqChk_spec _ DATA _ vals_chk.2 i (by rw [data_len]; exact hi)

/-- Period `24`. -/
theorem a_period (n : ℕ) : a (n + 24) = a n :=
  metric_shift (by norm_num) periodP9 ncols VALS vals_len vals (by decide +kernel) n

/-- `24` is the least period. -/
theorem a_least : ∀ q, 0 < q → q < 24 → ¬ ∀ n, a (n + q) = a n := by
  intro q h1 h2
  have hq : ∀ q, q < 24 → 0 < q → periodOK VALS q = false := by decide +kernel
  exact metric_not_shift (by norm_num) periodP9 ncols VALS vals_len vals (hq q h2 h1)


/-- The sum over one period is 132, so the mean is 132/24 (the comment's rounded mean). -/
theorem a_sum : ((List.range 24).map a).sum = 132 := by
  rw [show ((List.range 24).map a) = (List.range 24).map (fun i => VALS.getD i 0) from
    List.map_congr_left (fun i hi => vals i (by have := List.mem_range.mp hi; omega))]
  decide

end OeisA179410
