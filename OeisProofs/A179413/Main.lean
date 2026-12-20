import OeisProofs.Torus8.P12
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Nat.Even

/-!
# A179413 on the 8 × 8 torus

OEIS A179413: number of columns with alive cells in the A179412 cycle. Comments: period 66; lexicographically earliest rotation; mean 6.84848.

The initial pattern (EXAMPLE of A179412) has live cells (row, col)
`(2,1), (2,2), (3,1), (3,3), (4,2), (4,3), (5,2), (5,3)` on the 8 × 8 torus (`OeisProofs/Torus8/P12.lean`).
Its evolution has exact period 132 (`periodP12`, `leastP12`), and generations 66–131 are
generations 0–65 reflected by `c ↦ 7 - c` (`mirrorP12`), as the EXAMPLE says.
-/

namespace OeisA179413

open Torus8

/-- A179413: the number of columns containing a live cell at generation `n`. -/
def a (n : ℕ) : ℕ := ncols (trun P12 n)

/-- The DATA of the OEIS entry, `a(0..98)`. -/
def DATA : List ℕ := [3, 4, 5, 5, 6, 6, 6, 7, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 7, 8, 8, 8, 7, 7, 6, 3, 5, 5, 5, 6, 8, 7, 8, 8, 7, 7, 7, 8, 7, 8, 8, 8, 7, 7, 8, 8, 8, 6, 6, 7, 5, 6, 8, 7, 7, 8, 8, 8, 6, 7, 7, 8, 6, 6, 4, 3, 4, 5, 5, 6, 6, 6, 7, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 7, 8, 8, 8, 7, 7, 6, 3, 5, 5, 5, 6, 8, 7]

/-- One full period of the configuration (132 values). -/
def VALS : List ℕ := [3, 4, 5, 5, 6, 6, 6, 7, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 7, 8, 8, 8, 7, 7, 6, 3, 5, 5, 5, 6, 8, 7, 8, 8, 7, 7, 7, 8, 7, 8, 8, 8, 7, 7, 8, 8, 8, 6, 6, 7, 5, 6, 8, 7, 7, 8, 8, 8, 6, 7, 7, 8, 6, 6, 4, 3, 4, 5, 5, 6, 6, 6, 7, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 7, 8, 8, 8, 7, 7, 6, 3, 5, 5, 5, 6, 8, 7, 8, 8, 7, 7, 7, 8, 7, 8, 8, 8, 7, 7, 8, 8, 8, 6, 6, 7, 5, 6, 8, 7, 7, 8, 8, 8, 6, 7, 7, 8, 6, 6, 4]

theorem vals_chk : seqChk colsB VALS BP12 = true ∧ seqChk colsB DATA BP12 = true := by
  decide +kernel

theorem vals_len : VALS.length = 132 := by decide +kernel
theorem data_len : DATA.length = 99 := by decide +kernel

theorem vals (i : ℕ) (hi : i < 132) : a i = VALS.getD i 0 := by
  rw [a, cols_rep (rep_brun repP12 i)]
  exact seqChk_spec _ VALS _ vals_chk.1 i (by rw [vals_len]; exact hi)

theorem a_values : ∀ i, i < 99 → a i = DATA.getD i 0 := by
  intro i hi
  rw [a, cols_rep (rep_brun repP12 i)]
  exact seqChk_spec _ DATA _ vals_chk.2 i (by rw [data_len]; exact hi)

/-- Period `66`. -/
theorem a_period (n : ℕ) : a (n + 66) = a n :=
  metric_shift (by norm_num) periodP12 ncols VALS vals_len vals (by decide +kernel) n

/-- `66` is the least period. -/
theorem a_least : ∀ q, 0 < q → q < 66 → ¬ ∀ n, a (n + q) = a n := by
  intro q h1 h2
  have hq : ∀ q, q < 66 → 0 < q → periodOK VALS q = false := by decide +kernel
  exact metric_not_shift (by norm_num) periodP12 ncols VALS vals_len vals (hq q h2 h1)


/-- "The sequence begins (from offset 0) with its lexicographically earliest rotation". -/
theorem a_lex : ∀ r, r < 66 → ¬ (VALS.take 66).rotate r < VALS.take 66 := by decide +kernel

/-- The sum over one period is 452, so the mean is 452/66 (the comment's rounded mean). -/
theorem a_sum : ((List.range 66).map a).sum = 452 := by
  rw [show ((List.range 66).map a) = (List.range 66).map (fun i => VALS.getD i 0) from
    List.map_congr_left (fun i hi => vals i (by have := List.mem_range.mp hi; omega))]
  decide

end OeisA179413
