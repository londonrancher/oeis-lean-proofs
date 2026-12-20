import OeisProofs.Rows.Per
import OeisProofs.Rows.G56
import Mathlib.Tactic.IntervalCases

/-!
# A110910: number of configurations in the evolution of a row of `n` cells

OEIS A110910 (offset 0): "Configurations in the evolution of a line of n cells in Conway's Game of
Life, with 0=infinity." DATA: `a(0..65)`.

`a110910_ncard : ∀ n ≤ 65, (Set.range (run (row n))).ncard = DATA.getD n 0`. Here `Set.ncard` of an
infinite set is `0`, which is exactly the entry's convention "0 = infinity"; for `n = 56` the
configurations are pairwise distinct (`a110910_56_injective`).
-/

namespace OeisA110910

open Life Life.Rows

/-- The DATA of the OEIS entry, `a(0..65)`. -/
def DATA : List ℕ := [1, 2, 2, 2, 3, 8, 13, 15, 49, 22, 17, 17, 16, 26, 29, 41, 34, 25, 21, 26, 21, 21, 36, 31, 29,
  95, 25, 29, 34, 38, 105, 150, 61, 582, 43, 58, 92, 108, 263, 277, 50, 212, 59, 53, 57, 99, 55,
  170, 196, 812, 105, 54, 53, 85, 59, 81, 0, 418, 63, 63, 314, 117, 118, 170, 236, 104]

theorem a110910_ncard : ∀ n, n ≤ 65 → (Set.range (run (row n))).ncard = DATA.getD n 0 := by
  intro n h
  interval_cases n
  · exact perNcard chk0
  · exact perNcard chk1
  · exact perNcard chk2
  · exact perNcard chk3
  · exact perNcard chk4
  · exact perNcard chk5
  · exact perNcard chk6
  · exact perNcard chk7
  · exact perNcard chk8
  · exact perNcard chk9
  · exact perNcard chk10
  · exact perNcard chk11
  · exact perNcard chk12
  · exact perNcard chk13
  · exact perNcard chk14
  · exact perNcard chk15
  · exact perNcard chk16
  · exact perNcard chk17
  · exact perNcard chk18
  · exact perNcard chk19
  · exact perNcard chk20
  · exact perNcard chk21
  · exact perNcard chk22
  · exact perNcard chk23
  · exact perNcard chk24
  · exact perNcard chk25
  · exact perNcard chk26
  · exact perNcard chk27
  · exact perNcard chk28
  · exact perNcard chk29
  · exact perNcard chk30
  · exact perNcard chk31
  · exact perNcard chk32
  · exact perNcard chk33
  · exact perNcard chk34
  · exact perNcard chk35
  · exact perNcard chk36
  · exact perNcard chk37
  · exact perNcard chk38
  · exact perNcard chk39
  · exact perNcard chk40
  · exact perNcard chk41
  · exact perNcard chk42
  · exact perNcard chk43
  · exact perNcard chk44
  · exact perNcard chk45
  · exact perNcard chk46
  · exact perNcard chk47
  · exact perNcard chk48
  · exact perNcard chk49
  · exact perNcard chk50
  · exact perNcard chk51
  · exact perNcard chk52
  · exact perNcard chk53
  · exact perNcard chk54
  · exact perNcard chk55
  · exact (gliderFacts56).ncard
  · exact perNcard chk57
  · exact perNcard chk58
  · exact perNcard chk59
  · exact perNcard chk60
  · exact perNcard chk61
  · exact perNcard chk62
  · exact perNcard chk63
  · exact perNcard chk64
  · exact perNcard chk65

theorem a110910_56_injective : Function.Injective (run (row 56)) :=
  run_injective_of gliderFacts56.not_stab

theorem a110910_56_infinite : (Set.range (run (row 56))).Infinite :=
  range_infinite_of gliderFacts56.not_stab

end OeisA110910
