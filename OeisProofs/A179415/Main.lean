import OeisProofs.A179415.Fast
import OeisProofs.Life.Period

/-!
# A179415: population of the evolution of the EXAMPLE's 6-cell pattern on the infinite grid

OEIS A179415 (offset 0): `a(n)` is the number of live cells at generation `n` in Conway's Game of
Life on the infinite square grid, starting from the 6-cell pattern of the EXAMPLE (cells
`(2,2), (1,3), (4,3), (2,4), (5,4), (4,5)` as (column, row)); `a(0) = 6`. These six cells are
not connected, so the starting pattern is not itself a hexomino.
Comment: "For n >= 65, a(n)=16."

* `a179415_values`: the 70 DATA terms `a(0..69)`.
* `run_66 : run Stair 66 = run Stair 65`: from generation 65 on the pattern is a still life
  (the blockade, 4 blocks), and `65` is the least such generation (`still_least`).
* `a179415_stable : ∀ n ≥ 65, a179415 n = 16`; `a179415_64 : a179415 64 = 20`, so `65` is sharp
  (`a179415_stable_iff`).
-/

namespace OeisA179415

open Life OeisA179415.Fast

def S0 : List C := [(2, 2), (1, 3), (4, 3), (2, 4), (5, 4), (4, 5)]

/-- The 6-cell starting pattern of the EXAMPLE (generation 0; not connected). -/
def Stair : Finset C := S0.toFinset

/-- A179415. -/
def a179415 (n : ℕ) : ℕ := (run Stair n).card

/-- The DATA of the OEIS entry, `a(0..69)`. -/
def DATA : List ℕ := [6, 6, 6, 8, 10, 12, 16, 18, 20, 26, 24, 28, 30, 22, 32, 28, 32, 36, 48, 42, 56,
  34, 26, 28, 40, 38, 50, 48, 46, 64, 48, 46, 48, 46, 48, 56, 52, 66, 62, 66, 68, 86, 60, 70, 64, 72,
  50, 50, 50, 40, 42, 46, 48, 36, 38, 36, 42, 48, 46, 44, 34, 30, 26, 22, 20, 16, 16, 16, 16, 16]

theorem S0_inside : inside S0 = true := by decide +kernel
theorem S0_valid : valid (enc S0) = true := by decide +kernel
theorem rep0 : Rep Stair (enc S0) := rep_enc S0_inside S0_valid

theorem data_chk : goC DATA (enc S0) = true := by decide +kernel
theorem stab_chk : stabChk 65 1 (enc S0) = true := by decide +kernel

theorem a179415_values : (List.range 70).map a179415 = DATA := by
  apply List.ext_getElem
  · simp [DATA]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    exact goC_spec DATA data_chk rep0 i h2

theorem val (i : ℕ) (hi : i < 70) : a179415 i = DATA[i]'(by simpa [DATA] using hi) :=
  goC_spec DATA data_chk rep0 i _

theorem run_66 : run Stair (65 + 1) = run Stair 65 := (stabChk_spec rep0 stab_chk).1

theorem still : Stab Stair 65 1 := stab_of_eq (by norm_num) run_66

/-- No `Stab Stair T q` with `T < 65`: generation 65 is the first one of the final (still) state. -/
theorem still_least : ∀ T q, Stab Stair T q → 65 ≤ T :=
  stab_least_time (by norm_num) run_66 (stabChk_spec rep0 stab_chk).2.2

theorem a179415_stable : ∀ n, 65 ≤ n → a179415 n = 16 := by
  intro n hn
  unfold a179415
  rw [still.card_mod n hn, Nat.mod_one, Nat.add_zero]
  exact val 65 (by norm_num)

theorem a179415_64 : a179415 64 = 20 := val 64 (by norm_num)

theorem a179415_stable_iff (m : ℕ) : (∀ n, m ≤ n → a179415 n = 16) ↔ 65 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have := h 64 (by omega)
    rw [a179415_64] at this
    exact absurd this (by decide)
  · intro hm n hn; exact a179415_stable n (by omega)

end OeisA179415
