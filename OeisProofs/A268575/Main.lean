import OeisProofs.A268575.Fast
import OeisProofs.Life.Period

/-!
# A268575: population of the "Die hard" pattern in Conway's Game of Life

OEIS A268575 (offset 0): `a(n)` is the number of live cells at generation `n`, starting from the
7-cell Die hard pattern; `a(0) = 7`. Comment: "Population vanishes after 130 generations."

The cells are taken from the Mathematica program of the entry: live positions `{h+3, h+2}`,
`{h-3, h+1}`, `{h-2, h+1}`, `{h-2, h}`, `{h+2, h}`, `{h+3, h}`, `{h+4, h}`; we use the cell
`(i - h, j - h)` for the position `{i, j}`.

* `a268575_values`: the 131 DATA terms `a(0..130)`.
* `run_130 : run Diehard 130 = ∅` and `a268575_zero : ∀ n ≥ 130, a268575 n = 0`.
* `a268575_129 : a268575 129 = 2`, so `130` is sharp (`a268575_zero_iff`).
-/

namespace OeisA268575

open Life OeisA268575.Fast

def D0 : List C := [(3, 2), (-3, 1), (-2, 1), (-2, 0), (2, 0), (3, 0), (4, 0)]

/-- The Die hard pattern. -/
def Diehard : Finset C := D0.toFinset

/-- A268575. -/
def a268575 (n : ℕ) : ℕ := (run Diehard n).card

/-- The DATA of the OEIS entry, `a(0..130)`. -/
def DATA : List ℕ := [7, 8, 8, 11, 10, 10, 12, 12, 16, 16, 24, 18, 17, 19, 19, 25, 21, 30, 19, 21,
  18, 18, 22, 20, 20, 20, 23, 20, 23, 20, 15, 23, 15, 16, 16, 15, 16, 17, 20, 18, 19, 21, 25, 27, 30,
  33, 30, 36, 30, 29, 24, 22, 22, 23, 23, 37, 26, 26, 28, 31, 33, 35, 30, 30, 25, 23, 17, 15, 12, 16,
  12, 14, 11, 8, 9, 10, 13, 15, 22, 13, 15, 16, 17, 17, 24, 20, 25, 21, 29, 23, 27, 28, 37, 32, 40,
  22, 30, 23, 21, 21, 23, 17, 21, 17, 16, 16, 20, 15, 23, 18, 21, 20, 23, 20, 22, 13, 15, 10, 13, 9,
  11, 7, 5, 7, 6, 5, 6, 5, 3, 2, 0]

theorem D0_inside : inside D0 = true := by decide +kernel
theorem D0_valid : valid (enc D0) = true := by decide +kernel
theorem rep0 : Rep Diehard (enc D0) := rep_enc D0_inside D0_valid

theorem data_chk : goC DATA (enc D0) = true := by decide +kernel
theorem die_chk : go 130 (enc D0) = some 0 := by decide +kernel

theorem a268575_values : (List.range 131).map a268575 = DATA := by
  apply List.ext_getElem
  · simp [DATA]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    exact goC_spec DATA data_chk rep0 i h2

theorem run_130 : run Diehard 130 = ∅ := by
  have r := go_rep 130 rep0 die_chk
  have e : Rep (([] : List C).toFinset) 0 := rep_enc (by decide) (by decide)
  simpa using rep_unique r e

theorem a268575_zero : ∀ n, 130 ≤ n → a268575 n = 0 := by
  intro n hn
  unfold a268575
  rw [run_empty_of run_130 n hn, Finset.card_empty]

theorem a268575_129 : a268575 129 = 2 := by
  have := congrArg (fun l => l[129]!) a268575_values
  simpa [DATA] using this

/-- The pattern is empty from generation `m` on iff `m ≥ 130`. -/
theorem a268575_zero_iff (m : ℕ) : (∀ n, m ≤ n → a268575 n = 0) ↔ 130 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have := h 129 (by omega)
    rw [a268575_129] at this
    exact absurd this (by decide)
  · intro hm n hn; exact a268575_zero n (by omega)

theorem run_empty_iff (m : ℕ) : run Diehard m = ∅ ↔ 130 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h2 := run_empty_of h 129 (by omega)
    have := a268575_129
    rw [a268575, h2] at this
    exact absurd this (by decide)
  · intro hm; exact run_empty_of run_130 m hm

end OeisA268575
