import OeisProofs.A340488_Sigrist.Main

/-!
# OEIS A336033 and A336190: definitions

* A336033 (offset 1): `a(n)` is the number of `k` with `1 ≤ k < n` and
  `a(k) XOR ... XOR a(n-1) = 0`.
* A336190 (offset 0): `a(n)` is the least `k` such that `A336033(k) = n`.
-/

namespace OeisA336190

/-- XOR of all entries of a list. -/
def xorL (L : List ℕ) : ℕ := L.foldl (· ^^^ ·) 0

/-- Given the first `n` terms `L = [a 1, …, a n]`, the next term `a (n + 1)`: the number of
`k ∈ [1, n]` with `a k XOR … XOR a n = 0` (here `L.drop j = [a (j+1), …, a n]`, `k = j + 1`). -/
def nextTerm (L : List ℕ) : ℕ :=
  ((List.range L.length).filter (fun j => xorL (L.drop j) == 0)).length

/-- Append the next term. -/
def extend (L : List ℕ) : List ℕ := L ++ [nextTerm L]

/-- The first `n` terms of A336033. -/
def build (n : ℕ) : List ℕ := extend^[n] []

/-- **OEIS A336033** (offset `1`); `A336033 0 = 0` is a junk value. -/
def A336033 (n : ℕ) : ℕ := (build n).getD (n - 1) 0

/-- **OEIS A336190** (offset `0`): the least `k ≥ 1` with `A336033 k = n`
(`sInf ∅ = 0`; that the set is nonempty is proved in `Main.lean`). -/
noncomputable def A336190 (n : ℕ) : ℕ := sInf {k | 1 ≤ k ∧ A336033 k = n}

end OeisA336190
