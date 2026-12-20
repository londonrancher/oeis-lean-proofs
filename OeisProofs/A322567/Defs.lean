import OeisProofs.Tiling.Basic

/-!
# OEIS A322567: Langton's ant on the 2-uniform tiling (3.12.12; 3.4.3.12)

"Langton's ant on a tiling with vertex types (3.12.12; 3.4.3.12): number of black cells after n
moves of the ant when starting on a dodecagon" (facing an edge shared with another dodecagon).
Lars Blomberg. Rules (page COMMENTS): all tiles start white; on a white tile turn right, on a
black tile turn left (triangle 60°, square 90°, dodecagon 30°); flip the colour; move forward one
unit. FORMULA: "a(n+39) = a(n)+13 for n > 66285".

## The tiling (Jianing Song's PARI program `a322567.txt`), transcribed

The program stores six tile types per lattice cell: `1, 2, 3, 4` = the triangles east, south,
west and north of the square, `5` = the square, `6` = the dodecagon. A state is the cell, the
tile type and the direction `0..11` (`0` upwards) in which the ant entered the tile. Its table
`change_position([type, dir, color])` gives `[new_type, new_dir, dx, dy]`, read with the colour
*before* the flip. `tr` below is that table entry for entry (`b = true` is colour 1 = black);
inputs not in the table do not occur (the program has no default either). The program starts on a
dodecagon with direction 0 and counts the black tiles.
-/

namespace OeisA322567

/-- Jianing Song's table: `tr t d b = ((dx, dy), new_type, new_dir)`. -/
def tr : ℕ → ℕ → Bool → (ℤ × ℤ) × ℕ × ℕ
  | 1, 1, false => ((0, 0), 6, 11)
  | 1, 1, true => ((0, 0), 5, 3)
  | 1, 5, false => ((0, 0), 5, 3)
  | 1, 5, true => ((0, (-1)), 6, 7)
  | 1, 9, false => ((0, (-1)), 6, 7)
  | 1, 9, true => ((0, 0), 6, 11)
  | 2, 2, false => ((0, 0), 5, 0)
  | 2, 2, true => (((-1), (-1)), 6, 4)
  | 2, 6, false => (((-1), (-1)), 6, 4)
  | 2, 6, true => ((0, (-1)), 6, 8)
  | 2, 10, false => ((0, (-1)), 6, 8)
  | 2, 10, true => ((0, 0), 5, 0)
  | 3, 3, false => (((-1), 0), 6, 1)
  | 3, 3, true => (((-1), (-1)), 6, 5)
  | 3, 7, false => (((-1), (-1)), 6, 5)
  | 3, 7, true => ((0, 0), 5, 9)
  | 3, 11, false => ((0, 0), 5, 9)
  | 3, 11, true => (((-1), 0), 6, 1)
  | 4, 0, false => ((0, 0), 6, 10)
  | 4, 0, true => (((-1), 0), 6, 2)
  | 4, 4, false => (((-1), 0), 6, 2)
  | 4, 4, true => ((0, 0), 5, 6)
  | 4, 8, false => ((0, 0), 5, 6)
  | 4, 8, true => ((0, 0), 6, 10)
  | 5, 0, false => ((0, 0), 1, 9)
  | 5, 0, true => ((0, 0), 3, 3)
  | 5, 3, false => ((0, 0), 4, 0)
  | 5, 3, true => ((0, 0), 2, 6)
  | 5, 6, false => ((0, 0), 3, 3)
  | 5, 6, true => ((0, 0), 1, 9)
  | 5, 9, false => ((0, 0), 2, 6)
  | 5, 9, true => ((0, 0), 4, 0)
  | 6, 0, false => ((1, 1), 3, 11)
  | 6, 0, true => ((0, 1), 1, 1)
  | 6, 1, false => ((0, 1), 6, 0)
  | 6, 1, true => ((0, 1), 2, 2)
  | 6, 2, false => ((0, 1), 1, 1)
  | 6, 2, true => (((-1), 0), 6, 3)
  | 6, 3, false => ((0, 1), 2, 2)
  | 6, 3, true => ((0, 0), 4, 4)
  | 6, 4, false => (((-1), 0), 6, 3)
  | 6, 4, true => ((0, 0), 1, 5)
  | 6, 5, false => ((0, 0), 4, 4)
  | 6, 5, true => ((0, (-1)), 6, 6)
  | 6, 6, false => ((0, 0), 1, 5)
  | 6, 6, true => ((1, 0), 3, 7)
  | 6, 7, false => ((0, (-1)), 6, 6)
  | 6, 7, true => ((1, 0), 4, 8)
  | 6, 8, false => ((1, 0), 3, 7)
  | 6, 8, true => ((1, 0), 6, 9)
  | 6, 9, false => ((1, 0), 4, 8)
  | 6, 9, true => ((1, 1), 2, 10)
  | 6, 10, false => ((1, 0), 6, 9)
  | 6, 10, true => ((1, 1), 3, 11)
  | 6, 11, false => ((1, 1), 2, 10)
  | 6, 11, true => ((0, 1), 6, 0)
  | t, d, _ => ((0, 0), t, d)

/-- A starting state: empty tiling, tile of type `t` in cell `0`, direction `d`. -/
def st (t d : ℕ) : Tiling.Ant := ⟨∅, 0, t, d⟩

/-- The page's start: the dodecagon, direction 0. -/
def start : Tiling.Ant := st 6 0

/-- **A322567**: the number of black tiles after `n` moves. -/
def a322567 (n : ℕ) : ℕ := (Tiling.run tr start n).blk.card

set_option maxRecDepth 100000 in
/-- The DATA of A322567 as shown on the OEIS page (`a(0..68)`). -/
theorem a322567_values : (List.range 69).map a322567 =
    [0, 1, 2, 3, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11, 10, 9, 8, 7, 8, 9, 10, 11, 12, 11, 12, 13, 14, 15,
      16, 17, 18, 19, 18, 17, 16, 15, 14, 15, 14, 15, 16, 17, 18, 19, 20, 19, 20, 21, 22, 23, 24,
      25, 24, 25, 26, 27, 28, 27, 26, 27, 28, 29, 30, 31, 30, 29, 30, 31, 32] := by
  decide +kernel

end OeisA322567
