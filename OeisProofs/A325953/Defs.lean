import OeisProofs.Langton.Ant3

/-!
# OEIS A325953: Langton's ant in three dimensions, definition

"Langton's ant on a three-dimensional grid: number of black cells on the grid after n moves of
the ant." The ant starts on a completely white grid; order of operations: turn 90 degrees,
change cell colour, move forward one unit; white → turn right, make black; black → turn left,
make blue; blue → turn up, make yellow; yellow → turn down, make white.

Convention pinned against Charlie Neder's program linked from the OEIS page (a325953.py.txt):
initial frame `fr = (1,0,0)`, `rt = (0,1,0)`, `up = (0,0,1)`; white `fr, rt := rt, -fr`; black
`fr, rt := -rt, fr`; blue `fr, up := up, -fr`; yellow `fr, up := -up, fr`; then the colour
is increased mod 4 and the ant moves to `p + fr`. This is `Langton3.step3`.
-/

namespace OeisA325953

open Langton3

/-- The empty grid, ant at the origin with frame `(e₁, e₂, e₃)`. -/
def start : Ant3 := ⟨∅, ∅, ∅, 0, (1, 0, 0), (0, 1, 0), (0, 0, 1)⟩

/-- A325953: the number of black cells after `n` moves. -/
def a325953 (n : ℕ) : ℕ := (run3 start n).b1.card

set_option maxRecDepth 100000 in
/-- The DATA of A325953 as shown on the OEIS page (`a(0..71)`). -/
theorem a325953_values : (List.range 72).map a325953 =
    [0, 1, 2, 3, 4, 3, 4, 5, 6, 6, 7, 8, 7, 8, 9, 10, 10, 9, 8, 8, 7, 6, 6, 6, 7, 8, 9, 9, 10, 11,
      10, 11, 12, 11, 12, 13, 14, 14, 15, 16, 15, 16, 17, 18, 18, 17, 16, 16, 15, 14, 14, 14, 15,
      16, 17, 17, 18, 19, 18, 19, 20, 19, 20, 21, 22, 22, 21, 20, 20, 21, 20, 21] := by
  decide +kernel

end OeisA325953
