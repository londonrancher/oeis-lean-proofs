import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals

/-!
# OEIS A355080 — definition

The OEIS MATLAB program (Thomas Scheuerle):
```
function a = A355080( max_n )
a = 1:max_n;
for n = 1:max_n
j = length(find(a(1:n) == a(n)));
a = [a(1:n+j-1) a(n) a(n+j:end)];
end
a = a(1:max_n);
end
```
We transcribe it literally, with 0-based indices: pass `n` (0-based) reads `x = l[n]`,
`j = #{i ≤ n : l[i] = x}` and inserts a copy of `x` at 0-based index `n + j`
(MATLAB 1-based position `(n+1) + j`), i.e. after `l[0..n+j-1]`.
-/

namespace OeisA355080

/-- One pass of the MATLAB loop body, with 0-based pass index `n`. -/
def step (l : List ℕ) (n : ℕ) : List ℕ :=
  l.insertIdx (n + (l.take (n + 1)).count (l.getD n 0)) (l.getD n 0)

/-- The working list after the first `n` passes, started from `[1, 2, …, N]`. -/
def L (N n : ℕ) : List ℕ := (List.range n).foldl step (List.range' 1 N)

/-- `A355080(max_n)` of the MATLAB program: run all `N` passes, keep the first `N` entries. -/
def matlab (N : ℕ) : List ℕ := (L N N).take N

/-- `a n` (offset 1, `n ≥ 1`): the `n`-th entry of `A355080(n)`; `a 0 = 0` is junk. -/
def a (n : ℕ) : ℕ := (matlab n).getD (n - 1) 0

end OeisA355080
