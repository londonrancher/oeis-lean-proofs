import OeisProofs.Tiling.Basic

/-!
# OEIS A309064: Langton's ant on the snub square tiling (3.3.4.3.4)

"Langton's ant on a snub square tiling: number of black cells after n moves of the ant when
starting on a square" (a yellow square in the Wikipedia picture). Felix Fröhlich. Rules (page
COMMENTS): on a white square turn 90° right, on a white triangle turn 60° right, on a black
square turn 90° left, on a black triangle turn 60° left; flip the colour; move forward one unit.
FORMULA (Lars Blomberg, Aug 15 2019): "a(n+1025) = a(n) + 25 for n > 96420".

## The tiling (Jianing Song's PARI program `a309064_1.txt`), transcribed

The program stores six tile types per lattice cell: `1, 2, 3, 4` = the triangles south, east,
north and west of the red square, `5` = the red square, `6` = the yellow square. The ant's
heading is recorded as the type of the tile it came from. The table
`change_position([prev, cur, color])` gives `[next, dx, dy]`, read with the colour *before* the
flip. In `tr t d b` below, `t` is the current type, `d` the previous type, `b = true` is colour
1 (black); the result is `((dx, dy), next, t)`. Inputs not in the table do not occur. The program
starts on a yellow square (`tile_cur = 6`) with `tile_prev = 4`, and counts the black tiles.
-/

namespace OeisA309064

/-- Jianing Song's table: `tr cur prev b = ((dx, dy), next, cur)`. -/
def tr : ℕ → ℕ → Bool → (ℤ × ℤ) × ℕ × ℕ
  | 1, 3, false => ((0, 1), 5, 1)
  | 1, 3, true => (((-1), 0), 6, 1)
  | 1, 5, false => (((-1), 0), 6, 1)
  | 1, 5, true => ((0, 0), 3, 1)
  | 1, 6, false => ((0, 0), 3, 1)
  | 1, 6, true => ((0, 1), 5, 1)
  | 2, 4, false => ((0, 0), 5, 2)
  | 2, 4, true => ((0, (-1)), 6, 2)
  | 2, 5, false => ((0, (-1)), 6, 2)
  | 2, 5, true => ((0, 0), 4, 2)
  | 2, 6, false => ((0, 0), 4, 2)
  | 2, 6, true => ((0, 0), 5, 2)
  | 3, 1, false => ((0, 0), 5, 3)
  | 3, 1, true => ((0, 0), 6, 3)
  | 3, 5, false => ((0, 0), 6, 3)
  | 3, 5, true => ((0, 0), 1, 3)
  | 3, 6, false => ((0, 0), 1, 3)
  | 3, 6, true => ((0, 0), 5, 3)
  | 4, 2, false => ((1, 0), 5, 4)
  | 4, 2, true => ((0, 0), 6, 4)
  | 4, 5, false => ((0, 0), 6, 4)
  | 4, 5, true => ((0, 0), 2, 4)
  | 4, 6, false => ((0, 0), 2, 4)
  | 4, 6, true => ((1, 0), 5, 4)
  | 5, 1, false => ((0, 0), 2, 5)
  | 5, 1, true => (((-1), 0), 4, 5)
  | 5, 2, false => ((0, 0), 3, 5)
  | 5, 2, true => ((0, (-1)), 1, 5)
  | 5, 3, false => (((-1), 0), 4, 5)
  | 5, 3, true => ((0, 0), 2, 5)
  | 5, 4, false => ((0, (-1)), 1, 5)
  | 5, 4, true => ((0, 0), 3, 5)
  | 6, 1, false => ((0, 1), 2, 6)
  | 6, 1, true => ((0, 0), 4, 6)
  | 6, 2, false => ((0, 0), 3, 6)
  | 6, 2, true => ((1, 0), 1, 6)
  | 6, 3, false => ((0, 0), 4, 6)
  | 6, 3, true => ((0, 1), 2, 6)
  | 6, 4, false => ((1, 0), 1, 6)
  | 6, 4, true => ((0, 0), 3, 6)
  | t, d, _ => ((0, 0), t, d)

/-- The page's start: empty tiling, the yellow square of cell `0`, previous tile type 4. -/
def start : Tiling.Ant := ⟨∅, 0, 6, 4⟩

/-- **A309064**: the number of black tiles after `n` moves. -/
def a309064 (n : ℕ) : ℕ := (Tiling.run tr start n).blk.card

set_option maxRecDepth 100000 in
/-- The DATA of A309064 as shown on the OEIS page (`a(0..70)`). -/
theorem a309064_values : (List.range 71).map a309064 =
    [0, 1, 2, 3, 4, 5, 4, 5, 6, 7, 8, 9, 8, 9, 10, 11, 10, 9, 10, 11, 12, 13, 14, 13, 14, 15, 16,
      15, 16, 17, 18, 17, 16, 17, 18, 17, 16, 15, 16, 17, 18, 17, 16, 17, 18, 19, 20, 21, 20, 21,
      22, 23, 22, 23, 24, 25, 24, 23, 24, 25, 24, 25, 26, 27, 26, 27, 28, 29, 30, 31, 30] := by
  decide +kernel

/-- The start on a red square (`tile_cur = 5`, `tile_prev = 1`), from Jianing Song's comment. -/
def startRed : Tiling.Ant := ⟨∅, 0, 5, 1⟩

set_option maxRecDepth 100000 in
/-- The page's COMMENT (Jianing Song): starting on a red square instead gives
`0, 1, 2, 3, 4, 5, 4, 5, 6, 7, 8, 9, 8, 9, 10, 11, 10, 11, 12, 13, 12, ...`. -/
theorem red_values : (List.range 21).map (fun n => (Tiling.run tr startRed n).blk.card) =
    [0, 1, 2, 3, 4, 5, 4, 5, 6, 7, 8, 9, 8, 9, 10, 11, 10, 11, 12, 13, 12] := by
  decide +kernel

end OeisA309064
