import OeisProofs.Torus8.P9
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Nat.Even

/-!
# A179409 on the 8 × 8 torus

OEIS A179409: number of alive cells in the 48-pattern cycle on the 8 × 8 torus. Comments: period 24; the sequence starts with its lexicographically earliest rotation; all terms even; mean 16.9167.

The initial pattern (EXAMPLE of A179409, generation 0) has the six live cells (row, col)
`(2,2), (3,1), (3,4), (4,2), (4,5), (5,4)` on the 8 × 8 torus (`OeisProofs/Torus8/P9.lean`);
these cells are not connected, so the pattern is not itself a hexomino.
Its evolution has exact period 48 (`periodP9`, `leastP9`), and generations 24–47 are generations
0–23 reflected by `c ↦ 6 - c`, the pattern's own vertical axis (`mirrorP9`).
-/

namespace OeisA179409

open Torus8

/-- A179409: the number of live cells at generation `n`. -/
def a (n : ℕ) : ℕ := Finset.card (trun P9 n)

/-- The DATA of the OEIS entry, `a(0..71)`. -/
def DATA : List ℕ := [6, 6, 6, 8, 10, 12, 16, 18, 20, 26, 26, 28, 30, 22, 26, 16, 20, 18, 18, 20, 16, 20, 10, 8, 6, 6, 6, 8, 10, 12, 16, 18, 20, 26, 26, 28, 30, 22, 26, 16, 20, 18, 18, 20, 16, 20, 10, 8, 6, 6, 6, 8, 10, 12, 16, 18, 20, 26, 26, 28, 30, 22, 26, 16, 20, 18, 18, 20, 16, 20, 10, 8]

/-- One full period of the configuration (48 values). -/
def VALS : List ℕ := [6, 6, 6, 8, 10, 12, 16, 18, 20, 26, 26, 28, 30, 22, 26, 16, 20, 18, 18, 20, 16, 20, 10, 8, 6, 6, 6, 8, 10, 12, 16, 18, 20, 26, 26, 28, 30, 22, 26, 16, 20, 18, 18, 20, 16, 20, 10, 8]

theorem vals_chk : seqChk popB VALS BP9 = true ∧ seqChk popB DATA BP9 = true := by
  decide +kernel

theorem vals_len : VALS.length = 48 := by decide +kernel
theorem data_len : DATA.length = 72 := by decide +kernel

theorem vals (i : ℕ) (hi : i < 48) : a i = VALS.getD i 0 := by
  rw [a, pop_rep (rep_brun repP9 i)]
  exact seqChk_spec _ VALS _ vals_chk.1 i (by rw [vals_len]; exact hi)

theorem a_values : ∀ i, i < 72 → a i = DATA.getD i 0 := by
  intro i hi
  rw [a, pop_rep (rep_brun repP9 i)]
  exact seqChk_spec _ DATA _ vals_chk.2 i (by rw [data_len]; exact hi)

/-- Period `24`. -/
theorem a_period (n : ℕ) : a (n + 24) = a n :=
  metric_shift (by norm_num) periodP9 Finset.card VALS vals_len vals (by decide +kernel) n

/-- `24` is the least period. -/
theorem a_least : ∀ q, 0 < q → q < 24 → ¬ ∀ n, a (n + q) = a n := by
  intro q h1 h2
  have hq : ∀ q, q < 24 → 0 < q → periodOK VALS q = false := by decide +kernel
  exact metric_not_shift (by norm_num) periodP9 Finset.card VALS vals_len vals (hq q h2 h1)


/-- "The sequence begins (from offset 0) with its lexicographically earliest rotation". -/
theorem a_lex : ∀ r, r < 24 → ¬ (VALS.take 24).rotate r < VALS.take 24 := by decide +kernel

/-- The sum over one period is 406, so the mean is 406/24 (the comment's rounded mean). -/
theorem a_sum : ((List.range 24).map a).sum = 406 := by
  rw [show ((List.range 24).map a) = (List.range 24).map (fun i => VALS.getD i 0) from
    List.map_congr_left (fun i hi => vals i (by have := List.mem_range.mp hi; omega))]
  decide

/-- All terms are even. -/
theorem a_even (n : ℕ) : Even (a n) := by
  rw [show a n = a (n % 48) by rw [a, a, ← trun_mod periodP9], vals _ (Nat.mod_lt _ (by norm_num))]
  have h : ∀ i, i < 48 → Even (VALS.getD i 0) := by decide +kernel
  exact h _ (Nat.mod_lt _ (by norm_num))

end OeisA179409
