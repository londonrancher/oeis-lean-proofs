import OeisProofs.Rows.GDefs

/-!
# Solid squares and checkerboard squares

* `sq n`: the solid `n × n` square, cells `(x, y)` with `0 ≤ x, y < n`.
* `cb n`: the `n × n` checkerboard containing the diagonal `(i, i)`: cells `(x, y)` with
  `0 ≤ x, y < n` and `x + y` even.
-/

namespace Life

def sqL (n : ℕ) : List C :=
  (List.range n).flatMap fun (x : ℕ) => (List.range n).map fun (y : ℕ) => ((x : ℤ), (y : ℤ))

def sq (n : ℕ) : Finset C := (sqL n).toFinset

def cbL (n : ℕ) : List C :=
  (List.range n).flatMap fun (x : ℕ) =>
    ((List.range n).filter fun (y : ℕ) => (x + y) % 2 = 0).map fun (y : ℕ) => ((x : ℤ), (y : ℤ))

def cb (n : ℕ) : Finset C := (cbL n).toFinset

end Life
