import OeisProofs.Tiling.Basic

/-!
# OEIS A325631: Langton's ant on the elongated triangular tiling (3.3.3.4.4)

"Langton's ant on an elongated triangular tiling: number of black cells after n moves of the ant
when starting on a square" (facing an edge shared with a triangle). Felix Fröhlich; FORMULA
(Jinyuan Wang, Jul 15 2025): "a(n) = a(n-51) + 11 for n >= 1159". The page's rules: on a white
square turn 90° right, on a white triangle turn 60° right, on a black square turn 90° left, on a
black triangle turn 60° left; flip the colour of the tile; move forward one unit.

The page has no program, so the model is built from the geometry. With `h = 1 + √3/2`, the
lattice cell `(i, j)` contains three tiles:
* type `0`: the square `[i + j/2, i + 1 + j/2] × [j h, j h + 1]`;
* type `1`: the triangle standing on the top edge of that square (apex up);
* type `2`: the triangle hanging from the bottom edge of the square of cell `(i, j + 1)`
  (apex down, between the triangles of type `1` of the cells `(i, j)` and `(i + 1, j)`).

Headings are multiples of 30° (`0` = east, counterclockwise). A tile is left through the edge
whose outward normal is the new heading; `nbr t k` is the neighbour across the edge of a type `t`
tile with outward normal `k` (the edge normals are `0, 3, 6, 9` for the square, `1, 5, 9` for the
upward triangle and `3, 7, 11` for the downward triangle). Turning right by 90° (60°) is
`k ↦ k - 3` (`k ↦ k - 2`). `nbr_symm` checks that the neighbour relation is symmetric.
-/

namespace OeisA325631

/-- The neighbour across the edge with outward normal `k · 30°` of a tile of type `t` (offset of
the lattice cell, type). -/
def nbr : ℕ → ℕ → Option ((ℤ × ℤ) × ℕ)
  | 0, 0 => some ((1, 0), 0)
  | 0, 3 => some ((0, 0), 1)
  | 0, 6 => some ((-1, 0), 0)
  | 0, 9 => some ((0, -1), 2)
  | 1, 1 => some ((0, 0), 2)
  | 1, 5 => some ((-1, 0), 2)
  | 1, 9 => some ((0, 0), 0)
  | 2, 3 => some ((0, 1), 0)
  | 2, 7 => some ((0, 0), 1)
  | 2, 11 => some ((1, 0), 1)
  | _, _ => none

/-- The neighbour relation is symmetric: crossing an edge and then crossing it back (heading
reversed) returns to the same tile. -/
def nbrOK (t k : ℕ) : Bool :=
  match nbr t k with
  | some (o, u) => nbr u ((k + 6) % 12) == some (-o, t)
  | none => true

theorem nbr_symm : ∀ t < 3, ∀ k < 12, nbrOK t k = true := by
  decide +kernel

/-- The turning angle in units of 30°: 90° on squares, 60° on triangles. -/
def turn (t : ℕ) : ℕ := if t = 0 then 3 else 2

/-- The transition table: white (`false`) turns right, black (`true`) turns left; the heading
`d` of the ant is its direction of motion. -/
def tr (t d : ℕ) (b : Bool) : (ℤ × ℤ) × ℕ × ℕ :=
  let k := if b then (d + turn t) % 12 else (d + 12 - turn t) % 12
  match nbr t k with
  | some (o, u) => (o, u, k)
  | none => ((0, 0), t, k)

/-- The start: empty tiling, the square of cell `0`, heading north (towards the triangle on its
top edge). -/
def start : Tiling.Ant := ⟨∅, 0, 0, 3⟩

/-- **A325631**: the number of black tiles after `n` moves. -/
def a325631 (n : ℕ) : ℕ := (Tiling.run tr start n).blk.card

set_option maxRecDepth 100000 in
/-- The DATA of A325631 as shown on the OEIS page (`a(0..68)`). -/
theorem a325631_values : (List.range 69).map a325631 =
    [0, 1, 2, 3, 4, 5, 4, 5, 6, 7, 8, 9, 8, 9, 10, 11, 12, 13, 12, 13, 14, 15, 14, 13, 14, 15, 16,
      15, 16, 17, 16, 15, 16, 17, 18, 17, 16, 15, 16, 17, 18, 19, 20, 19, 18, 19, 20, 19, 20, 21,
      22, 23, 24, 23, 22, 23, 22, 23, 22, 21, 20, 19, 18, 19, 18, 17, 18, 19, 20] := by
  decide +kernel

end OeisA325631
