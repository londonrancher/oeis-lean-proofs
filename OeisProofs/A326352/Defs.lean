import OeisProofs.Langton.Two

/-!
# OEIS A326352: two Langton's ants, definition

"Total number of black cells after n iterations of Langton's ant with two ants on the grid
placed side-by-side with one empty square between them and initially looking in the same
direction."

Convention of the OEIS program (Rémy Sigrist, a326352.gp.txt): ants at `-1` and `+1` (complex
plane) facing `+I` (north, our `d = 1`); on a white cell the direction is multiplied by `I`
(left turn, our `tw = 1`), on a black cell by `-I`; both ants read their colours first, then the
set of their cells is flipped (a shared cell only once), then both move. This is `step2 1`.
-/

namespace OeisA326352

open Langton

/-- The empty grid, ants at `(-1, 0)` and `(1, 0)` facing north. -/
def start : Ant2 := ⟨∅, (-1, 0), 1, (1, 0), 1⟩

/-- A326352. -/
def a326352 (n : ℕ) : ℕ := (run2 1 start n).blk.card

set_option maxRecDepth 100000 in
/-- The DATA of A326352 as shown on the OEIS page (`a(0..67)`). -/
theorem a326352_values : (List.range 68).map a326352 =
    [0, 2, 4, 6, 8, 6, 6, 6, 6, 8, 6, 8, 10, 12, 14, 12, 12, 12, 12, 14, 12, 12, 12, 12, 14, 12,
      14, 16, 18, 20, 18, 18, 16, 16, 18, 16, 18, 20, 22, 24, 22, 22, 22, 22, 24, 22, 22, 22, 22,
      24, 22, 24, 26, 28, 30, 28, 28, 26, 26, 28, 28, 30, 30, 32, 34, 34, 36, 34] := by
  decide +kernel

end OeisA326352
