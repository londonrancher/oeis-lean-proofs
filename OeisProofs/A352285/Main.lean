import OeisProofs.Squares.PerC
import OeisProofs.Squares.GC47
import OeisProofs.Squares.GC55
import OeisProofs.Squares.GC59
import Mathlib.Tactic.IntervalCases

/-!
# A352285: steps for a checkerboard square with a diagonal of `n` cells to die out or cycle

OEIS A352285 (offset 1): "The number of steps in Conway's Game of Life for the smallest square
checkerboard pattern with a diagonal of n live cells to die out or enter a cycle, or -1 if it never
cycles." DATA: `a(1..63)`. The pattern `cb n` is the `n × n` checkerboard containing the diagonal
`(i, i)` (cells with `x + y` even); this reading reproduces all 63 DATA terms.

`a352285_spec`: either `a(n) = -1` and `cb n` never becomes periodic (`n = 47, 55, 59`: 8 gliders
escape), or `a(n)` is the least `T` with `Stab (cb n) T p` for some `p`.
-/

namespace OeisA352285

open Life Life.Rows Life.Sq

/-- The DATA of the OEIS entry, `a(1..63)`. -/
def DATA : List ℤ := [1, 1, 1, 1, 3, 4, 4, 4, 40, 7, 58, 9, 38, 8, 37, 29, 71, 55, 51, 41, 49, 70, 60, 93, 102, 79,
  333, 123, 181, 69, 200, 279, 372, 117, 188, 212, 122, 137, 263, 576, 96, 149, 225, 169, 150,
  276, -1, 304, 281, 106, 215, 160, 206, 197, -1, 359, 221, 355, -1, 447, 178, 314, 431]

/-- `a(n)` for `n = 1, …, 63`: either `-1` and the evolution never becomes periodic, or `a(n) ≥ 0`
is the least generation from which the evolution of `cb n` is periodic. -/
theorem a352285_spec : ∀ n, 1 ≤ n → n ≤ 63 →
    (DATA.getD (n - 1) 0 = -1 ∧ ∀ T q, ¬ Stab (cb n) T q) ∨
    (0 ≤ DATA.getD (n - 1) 0 ∧ (∃ p, Stab (cb n) (DATA.getD (n - 1) 0).toNat p) ∧
      ∀ T' q, Stab (cb n) T' q → (DATA.getD (n - 1) 0).toNat ≤ T') := by
  intro n h1 h2
  interval_cases n
  · right
    have e : (DATA.getD (1 - 1) 0).toNat = TC 1 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC1).1⟩, (fateC chkC1).2.1⟩
  · right
    have e : (DATA.getD (2 - 1) 0).toNat = TC 2 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC2).1⟩, (fateC chkC2).2.1⟩
  · right
    have e : (DATA.getD (3 - 1) 0).toNat = TC 3 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC3).1⟩, (fateC chkC3).2.1⟩
  · right
    have e : (DATA.getD (4 - 1) 0).toNat = TC 4 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC4).1⟩, (fateC chkC4).2.1⟩
  · right
    have e : (DATA.getD (5 - 1) 0).toNat = TC 5 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC5).1⟩, (fateC chkC5).2.1⟩
  · right
    have e : (DATA.getD (6 - 1) 0).toNat = TC 6 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC6).1⟩, (fateC chkC6).2.1⟩
  · right
    have e : (DATA.getD (7 - 1) 0).toNat = TC 7 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC7).1⟩, (fateC chkC7).2.1⟩
  · right
    have e : (DATA.getD (8 - 1) 0).toNat = TC 8 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC8).1⟩, (fateC chkC8).2.1⟩
  · right
    have e : (DATA.getD (9 - 1) 0).toNat = TC 9 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC9).1⟩, (fateC chkC9).2.1⟩
  · right
    have e : (DATA.getD (10 - 1) 0).toNat = TC 10 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC10).1⟩, (fateC chkC10).2.1⟩
  · right
    have e : (DATA.getD (11 - 1) 0).toNat = TC 11 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC11).1⟩, (fateC chkC11).2.1⟩
  · right
    have e : (DATA.getD (12 - 1) 0).toNat = TC 12 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC12).1⟩, (fateC chkC12).2.1⟩
  · right
    have e : (DATA.getD (13 - 1) 0).toNat = TC 13 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC13).1⟩, (fateC chkC13).2.1⟩
  · right
    have e : (DATA.getD (14 - 1) 0).toNat = TC 14 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC14).1⟩, (fateC chkC14).2.1⟩
  · right
    have e : (DATA.getD (15 - 1) 0).toNat = TC 15 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC15).1⟩, (fateC chkC15).2.1⟩
  · right
    have e : (DATA.getD (16 - 1) 0).toNat = TC 16 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC16).1⟩, (fateC chkC16).2.1⟩
  · right
    have e : (DATA.getD (17 - 1) 0).toNat = TC 17 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC17).1⟩, (fateC chkC17).2.1⟩
  · right
    have e : (DATA.getD (18 - 1) 0).toNat = TC 18 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC18).1⟩, (fateC chkC18).2.1⟩
  · right
    have e : (DATA.getD (19 - 1) 0).toNat = TC 19 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC19).1⟩, (fateC chkC19).2.1⟩
  · right
    have e : (DATA.getD (20 - 1) 0).toNat = TC 20 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC20).1⟩, (fateC chkC20).2.1⟩
  · right
    have e : (DATA.getD (21 - 1) 0).toNat = TC 21 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC21).1⟩, (fateC chkC21).2.1⟩
  · right
    have e : (DATA.getD (22 - 1) 0).toNat = TC 22 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC22).1⟩, (fateC chkC22).2.1⟩
  · right
    have e : (DATA.getD (23 - 1) 0).toNat = TC 23 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC23).1⟩, (fateC chkC23).2.1⟩
  · right
    have e : (DATA.getD (24 - 1) 0).toNat = TC 24 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC24).1⟩, (fateC chkC24).2.1⟩
  · right
    have e : (DATA.getD (25 - 1) 0).toNat = TC 25 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC25).1⟩, (fateC chkC25).2.1⟩
  · right
    have e : (DATA.getD (26 - 1) 0).toNat = TC 26 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC26).1⟩, (fateC chkC26).2.1⟩
  · right
    have e : (DATA.getD (27 - 1) 0).toNat = TC 27 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC27).1⟩, (fateC chkC27).2.1⟩
  · right
    have e : (DATA.getD (28 - 1) 0).toNat = TC 28 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC28).1⟩, (fateC chkC28).2.1⟩
  · right
    have e : (DATA.getD (29 - 1) 0).toNat = TC 29 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC29).1⟩, (fateC chkC29).2.1⟩
  · right
    have e : (DATA.getD (30 - 1) 0).toNat = TC 30 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC30).1⟩, (fateC chkC30).2.1⟩
  · right
    have e : (DATA.getD (31 - 1) 0).toNat = TC 31 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC31).1⟩, (fateC chkC31).2.1⟩
  · right
    have e : (DATA.getD (32 - 1) 0).toNat = TC 32 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC32).1⟩, (fateC chkC32).2.1⟩
  · right
    have e : (DATA.getD (33 - 1) 0).toNat = TC 33 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC33).1⟩, (fateC chkC33).2.1⟩
  · right
    have e : (DATA.getD (34 - 1) 0).toNat = TC 34 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC34).1⟩, (fateC chkC34).2.1⟩
  · right
    have e : (DATA.getD (35 - 1) 0).toNat = TC 35 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC35).1⟩, (fateC chkC35).2.1⟩
  · right
    have e : (DATA.getD (36 - 1) 0).toNat = TC 36 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC36).1⟩, (fateC chkC36).2.1⟩
  · right
    have e : (DATA.getD (37 - 1) 0).toNat = TC 37 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC37).1⟩, (fateC chkC37).2.1⟩
  · right
    have e : (DATA.getD (38 - 1) 0).toNat = TC 38 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC38).1⟩, (fateC chkC38).2.1⟩
  · right
    have e : (DATA.getD (39 - 1) 0).toNat = TC 39 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC39).1⟩, (fateC chkC39).2.1⟩
  · right
    have e : (DATA.getD (40 - 1) 0).toNat = TC 40 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC40).1⟩, (fateC chkC40).2.1⟩
  · right
    have e : (DATA.getD (41 - 1) 0).toNat = TC 41 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC41).1⟩, (fateC chkC41).2.1⟩
  · right
    have e : (DATA.getD (42 - 1) 0).toNat = TC 42 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC42).1⟩, (fateC chkC42).2.1⟩
  · right
    have e : (DATA.getD (43 - 1) 0).toNat = TC 43 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC43).1⟩, (fateC chkC43).2.1⟩
  · right
    have e : (DATA.getD (44 - 1) 0).toNat = TC 44 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC44).1⟩, (fateC chkC44).2.1⟩
  · right
    have e : (DATA.getD (45 - 1) 0).toNat = TC 45 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC45).1⟩, (fateC chkC45).2.1⟩
  · right
    have e : (DATA.getD (46 - 1) 0).toNat = TC 46 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC46).1⟩, (fateC chkC46).2.1⟩
  · left; exact ⟨by decide, (gliderFactsC47).not_stab⟩
  · right
    have e : (DATA.getD (48 - 1) 0).toNat = TC 48 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC48).1⟩, (fateC chkC48).2.1⟩
  · right
    have e : (DATA.getD (49 - 1) 0).toNat = TC 49 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC49).1⟩, (fateC chkC49).2.1⟩
  · right
    have e : (DATA.getD (50 - 1) 0).toNat = TC 50 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC50).1⟩, (fateC chkC50).2.1⟩
  · right
    have e : (DATA.getD (51 - 1) 0).toNat = TC 51 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC51).1⟩, (fateC chkC51).2.1⟩
  · right
    have e : (DATA.getD (52 - 1) 0).toNat = TC 52 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC52).1⟩, (fateC chkC52).2.1⟩
  · right
    have e : (DATA.getD (53 - 1) 0).toNat = TC 53 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC53).1⟩, (fateC chkC53).2.1⟩
  · right
    have e : (DATA.getD (54 - 1) 0).toNat = TC 54 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC54).1⟩, (fateC chkC54).2.1⟩
  · left; exact ⟨by decide, (gliderFactsC55).not_stab⟩
  · right
    have e : (DATA.getD (56 - 1) 0).toNat = TC 56 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC56).1⟩, (fateC chkC56).2.1⟩
  · right
    have e : (DATA.getD (57 - 1) 0).toNat = TC 57 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC57).1⟩, (fateC chkC57).2.1⟩
  · right
    have e : (DATA.getD (58 - 1) 0).toNat = TC 58 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC58).1⟩, (fateC chkC58).2.1⟩
  · left; exact ⟨by decide, (gliderFactsC59).not_stab⟩
  · right
    have e : (DATA.getD (60 - 1) 0).toNat = TC 60 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC60).1⟩, (fateC chkC60).2.1⟩
  · right
    have e : (DATA.getD (61 - 1) 0).toNat = TC 61 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC61).1⟩, (fateC chkC61).2.1⟩
  · right
    have e : (DATA.getD (62 - 1) 0).toNat = TC 62 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC62).1⟩, (fateC chkC62).2.1⟩
  · right
    have e : (DATA.getD (63 - 1) 0).toNat = TC 63 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateC chkC63).1⟩, (fateC chkC63).2.1⟩

/-- `cb 47`: a period-2 stationary part plus gliders that never interact; the configurations
are pairwise distinct. -/
theorem a352285_47 : StatPer (cb 47) 2 ∧ Function.Injective (run (cb 47)) :=
  ⟨(gliderFactsC47).statPer, run_injective_of (gliderFactsC47).not_stab⟩

/-- `cb 55`: a period-2 stationary part plus gliders that never interact; the configurations
are pairwise distinct. -/
theorem a352285_55 : StatPer (cb 55) 2 ∧ Function.Injective (run (cb 55)) :=
  ⟨(gliderFactsC55).statPer, run_injective_of (gliderFactsC55).not_stab⟩

/-- `cb 59`: a period-2 stationary part plus gliders that never interact; the configurations
are pairwise distinct. -/
theorem a352285_59 : StatPer (cb 59) 2 ∧ Function.Injective (run (cb 59)) :=
  ⟨(gliderFactsC59).statPer, run_injective_of (gliderFactsC59).not_stab⟩

/-- EXAMPLE: `a(5) = 3`: the checkerboard with a diagonal of 5 cells becomes periodic at generation 3
(four parallel blinkers), with period 2. -/
theorem a352285_example : Stab (cb 5) 3 2 ∧ ∀ T' q, Stab (cb 5) T' q → 3 ≤ T' :=
  ⟨(fateC chkC5).1, (fateC chkC5).2.1⟩

end OeisA352285
