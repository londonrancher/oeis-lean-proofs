import OeisProofs.Life.Basic

/-!
# A268857: number of live cells in Conway's Game of Life from the R-pentomino

OEIS A268857 (offset 0): `a(n)` is the population at generation `n`, `a(0) = 5`.
The R-pentomino is
```
 .##
 ##.
 .#.
```
taken here as the cells `(1,0), (2,0), (0,1), (1,1), (1,2)` (row index `y` increasing downwards;
the orientation does not matter for the populations, by symmetry of the Life rule).
-/

namespace OeisA268857

open Life

/-- The R-pentomino. -/
def Rpent : Finset C := {(1, 0), (2, 0), (0, 1), (1, 1), (1, 2)}

/-- A268857. -/
def a268857 (n : ℕ) : ℕ := (run Rpent n).card

end OeisA268857
