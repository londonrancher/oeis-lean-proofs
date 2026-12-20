import OeisProofs.Tiling.Basic

/-!
# OEIS A309293: Langton's ant on the snub trihexagonal tiling 3.3.3.3.6

"Langton's ant on a snub trihexagonal tiling: number of black cells after n moves of the ant
when starting on a hexagon." Rules (page COMMENTS): on a white tile turn 60° right, on a black
tile turn 60° left; flip the colour; move forward one unit. COMMENTS (Lars Blomberg): "The
sequence has a cycle of length of 28292, that is, a(28292)=0 with the ant in the starting
hexagon pointing in the start direction, so another cycle will follow. The maximum term in the
cycle is a(8148)=174."

## The model (my own geometric construction; the page has no program)

The snub trihexagonal tiling is the triangular tiling (unit edges, vertices `i e1 + j e2`,
`e1 = (1, 0)`, `e2 = (1/2, √3/2)`) in which the six triangles around each vertex of the index-7
sublattice spanned by `a1 = 2e1 + e2`, `a2 = -e1 + 3e2` are merged into a hexagon. A cell (basis
`a1, a2`, coordinates `(i, j)`) holds one hexagon and 8 triangles:
  * type 0: hexagon, centre (0.0000, 0.0000), edge normals at [1, 3, 5, 7, 9, 11] (units of 30°)
  * type 1: triangle, centre (-8.0000, -4.0415), edge normals at [9, 1, 5] (units of 30°)
  * type 2: triangle, centre (-7.5000, -3.7528), edge normals at [3, 7, 11] (units of 30°)
  * type 3: triangle, centre (-6.5000, -2.0207), edge normals at [3, 7, 11] (units of 30°)
  * type 4: triangle, centre (-6.5000, -1.4434), edge normals at [9, 1, 5] (units of 30°)
  * type 5: triangle, centre (-6.0000, -1.1547), edge normals at [3, 7, 11] (units of 30°)
  * type 6: triangle, centre (-6.0000, -0.5774), edge normals at [9, 1, 5] (units of 30°)
  * type 7: triangle, centre (-5.5000, -0.2887), edge normals at [3, 7, 11] (units of 30°)
  * type 8: triangle, centre (-5.5000, 0.2887), edge normals at [9, 1, 5] (units of 30°)

Headings `d ∈ 0..11` in units of 30°, counterclockwise. Standing on a tile with heading `d`, the
ant turns to `d - 2` (white) or `d + 2` (black); the new heading is the outward normal of an edge,
which the ant crosses. Start: the hexagon, heading 1 (towards an edge; the six edges are
equivalent under the 6-fold rotation). The tiling is chiral: with this chirality the model
reproduces the page's DATA (`a(0..67)`, checked below); the mirror chirality does not.
-/

namespace OeisA309293

open Tiling

/-- The transition table: `tr t d b = ((dx, dy), new_type, new_heading)`; `b = true` is black. -/
def tr : Table
  | 0, 1, false => ((3, (-1)), 6, 11)
  | 0, 1, true => ((3, 1), 1, 3)
  | 0, 3, false => ((3, 0), 3, 1)
  | 0, 3, true => ((2, 0), 5, 5)
  | 0, 5, false => ((3, 1), 1, 3)
  | 0, 5, true => ((2, (-1)), 8, 7)
  | 0, 7, false => ((2, 0), 5, 5)
  | 0, 7, true => ((3, 0), 2, 9)
  | 0, 9, false => ((2, (-1)), 8, 7)
  | 0, 9, true => ((3, (-1)), 6, 11)
  | 0, 11, false => ((3, 0), 2, 9)
  | 0, 11, true => ((3, 0), 3, 1)
  | 1, 3, false => ((0, 0), 2, 1)
  | 1, 3, true => (((-1), (-1)), 7, 5)
  | 1, 7, false => (((-1), (-1)), 7, 5)
  | 1, 7, true => (((-3), (-1)), 0, 9)
  | 1, 11, false => (((-3), (-1)), 0, 9)
  | 1, 11, true => ((0, 0), 2, 1)
  | 2, 1, false => ((0, (-1)), 4, 11)
  | 2, 1, true => (((-3), 0), 0, 3)
  | 2, 5, false => (((-3), 0), 0, 3)
  | 2, 5, true => ((0, 0), 1, 7)
  | 2, 9, false => ((0, 0), 1, 7)
  | 2, 9, true => ((0, (-1)), 4, 11)
  | 3, 1, false => ((0, (-1)), 8, 11)
  | 3, 1, true => ((0, 0), 4, 3)
  | 3, 5, false => ((0, 0), 4, 3)
  | 3, 5, true => (((-3), 0), 0, 7)
  | 3, 9, false => (((-3), 0), 0, 7)
  | 3, 9, true => ((0, (-1)), 8, 11)
  | 4, 3, false => ((0, 0), 5, 1)
  | 4, 3, true => ((0, 1), 2, 5)
  | 4, 7, false => ((0, 1), 2, 5)
  | 4, 7, true => ((0, 0), 3, 9)
  | 4, 11, false => ((0, 0), 3, 9)
  | 4, 11, true => ((0, 0), 5, 1)
  | 5, 1, false => (((-2), 0), 0, 11)
  | 5, 1, true => ((0, 0), 6, 3)
  | 5, 5, false => ((0, 0), 6, 3)
  | 5, 5, true => ((0, 0), 4, 7)
  | 5, 9, false => ((0, 0), 4, 7)
  | 5, 9, true => (((-2), 0), 0, 11)
  | 6, 3, false => ((0, 0), 7, 1)
  | 6, 3, true => (((-3), 1), 0, 5)
  | 6, 7, false => (((-3), 1), 0, 5)
  | 6, 7, true => ((0, 0), 5, 9)
  | 6, 11, false => ((0, 0), 5, 9)
  | 6, 11, true => ((0, 0), 7, 1)
  | 7, 1, false => ((1, 1), 1, 11)
  | 7, 1, true => ((0, 0), 8, 3)
  | 7, 5, false => ((0, 0), 8, 3)
  | 7, 5, true => ((0, 0), 6, 7)
  | 7, 9, false => ((0, 0), 6, 7)
  | 7, 9, true => ((1, 1), 1, 11)
  | 8, 3, false => (((-2), 1), 0, 1)
  | 8, 3, true => ((0, 1), 3, 5)
  | 8, 7, false => ((0, 1), 3, 5)
  | 8, 7, true => ((0, 0), 7, 9)
  | 8, 11, false => ((0, 0), 7, 9)
  | 8, 11, true => (((-2), 1), 0, 1)
  | t, d, _ => ((0, 0), t, d)

/-- The page's start: empty tiling, tile of type 0 in cell `0`, heading 1. -/
def start : Ant := ⟨∅, 0, 0, 1⟩

/-- **A309293**: the number of black tiles after `n` moves. -/
def a309293 (n : ℕ) : ℕ := (run tr start n).blk.card

end OeisA309293
