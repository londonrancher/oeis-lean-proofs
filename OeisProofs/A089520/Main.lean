import OeisProofs.Squares.PerS
import OeisProofs.Squares.GS58
import OeisProofs.Squares.GS59
import Mathlib.Tactic.IntervalCases

/-!
# A089520: steps for a solid `n × n` square to die out or start to cycle

OEIS A089520 (offset 1): "the number of steps it takes for an n X n square, in which all the cells
are in the "on" state, to die out or start to cycle, or -1 if there is no cycle." DATA: `a(1..63)`.

`a089520_spec`: for each `n ≤ 63`, either `a(n) = -1` and the evolution of `sq n` is never
eventually periodic (`n = 58, 59`: 8 gliders escape), or `a(n)` is the least `T` with
`Stab (sq n) T p` for some `p` (dying out is the case `run = ∅`, period 1).
-/

namespace OeisA089520

open Life Life.Rows Life.Sq

/-- The DATA of the OEIS entry, `a(1..63)`. -/
def DATA : List ℤ := [1, 0, 5, 4, 11, 5, 5, 6, 16, 17, 32, 9, 18, 9, 22, 11, 33, 17, 20, 12, 26, 13, 48, 15, 46, 26,
  295, 45, 154, 38, 62, 309, 38, 87, 78, 53, 96, 150, 641, 69, 82, 265, 216, 70, 70, 70, 120,
  401, 107, 78, 70, 351, 318, 109, 297, 95, 122, -1, -1, 85, 232, 294, 127]

/-- `a(n)` for `n = 1, …, 63`: either `-1` and the evolution never becomes periodic, or `a(n) ≥ 0`
is the least generation from which the evolution of `sq n` is periodic. -/
theorem a089520_spec : ∀ n, 1 ≤ n → n ≤ 63 →
    (DATA.getD (n - 1) 0 = -1 ∧ ∀ T q, ¬ Stab (sq n) T q) ∨
    (0 ≤ DATA.getD (n - 1) 0 ∧ (∃ p, Stab (sq n) (DATA.getD (n - 1) 0).toNat p) ∧
      ∀ T' q, Stab (sq n) T' q → (DATA.getD (n - 1) 0).toNat ≤ T') := by
  intro n h1 h2
  interval_cases n
  · right
    have e : (DATA.getD (1 - 1) 0).toNat = TS 1 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS1).1⟩, (fateS chkS1).2.1⟩
  · right
    have e : (DATA.getD (2 - 1) 0).toNat = TS 2 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS2).1⟩, (fateS chkS2).2.1⟩
  · right
    have e : (DATA.getD (3 - 1) 0).toNat = TS 3 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS3).1⟩, (fateS chkS3).2.1⟩
  · right
    have e : (DATA.getD (4 - 1) 0).toNat = TS 4 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS4).1⟩, (fateS chkS4).2.1⟩
  · right
    have e : (DATA.getD (5 - 1) 0).toNat = TS 5 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS5).1⟩, (fateS chkS5).2.1⟩
  · right
    have e : (DATA.getD (6 - 1) 0).toNat = TS 6 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS6).1⟩, (fateS chkS6).2.1⟩
  · right
    have e : (DATA.getD (7 - 1) 0).toNat = TS 7 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS7).1⟩, (fateS chkS7).2.1⟩
  · right
    have e : (DATA.getD (8 - 1) 0).toNat = TS 8 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS8).1⟩, (fateS chkS8).2.1⟩
  · right
    have e : (DATA.getD (9 - 1) 0).toNat = TS 9 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS9).1⟩, (fateS chkS9).2.1⟩
  · right
    have e : (DATA.getD (10 - 1) 0).toNat = TS 10 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS10).1⟩, (fateS chkS10).2.1⟩
  · right
    have e : (DATA.getD (11 - 1) 0).toNat = TS 11 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS11).1⟩, (fateS chkS11).2.1⟩
  · right
    have e : (DATA.getD (12 - 1) 0).toNat = TS 12 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS12).1⟩, (fateS chkS12).2.1⟩
  · right
    have e : (DATA.getD (13 - 1) 0).toNat = TS 13 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS13).1⟩, (fateS chkS13).2.1⟩
  · right
    have e : (DATA.getD (14 - 1) 0).toNat = TS 14 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS14).1⟩, (fateS chkS14).2.1⟩
  · right
    have e : (DATA.getD (15 - 1) 0).toNat = TS 15 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS15).1⟩, (fateS chkS15).2.1⟩
  · right
    have e : (DATA.getD (16 - 1) 0).toNat = TS 16 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS16).1⟩, (fateS chkS16).2.1⟩
  · right
    have e : (DATA.getD (17 - 1) 0).toNat = TS 17 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS17).1⟩, (fateS chkS17).2.1⟩
  · right
    have e : (DATA.getD (18 - 1) 0).toNat = TS 18 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS18).1⟩, (fateS chkS18).2.1⟩
  · right
    have e : (DATA.getD (19 - 1) 0).toNat = TS 19 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS19).1⟩, (fateS chkS19).2.1⟩
  · right
    have e : (DATA.getD (20 - 1) 0).toNat = TS 20 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS20).1⟩, (fateS chkS20).2.1⟩
  · right
    have e : (DATA.getD (21 - 1) 0).toNat = TS 21 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS21).1⟩, (fateS chkS21).2.1⟩
  · right
    have e : (DATA.getD (22 - 1) 0).toNat = TS 22 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS22).1⟩, (fateS chkS22).2.1⟩
  · right
    have e : (DATA.getD (23 - 1) 0).toNat = TS 23 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS23).1⟩, (fateS chkS23).2.1⟩
  · right
    have e : (DATA.getD (24 - 1) 0).toNat = TS 24 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS24).1⟩, (fateS chkS24).2.1⟩
  · right
    have e : (DATA.getD (25 - 1) 0).toNat = TS 25 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS25).1⟩, (fateS chkS25).2.1⟩
  · right
    have e : (DATA.getD (26 - 1) 0).toNat = TS 26 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS26).1⟩, (fateS chkS26).2.1⟩
  · right
    have e : (DATA.getD (27 - 1) 0).toNat = TS 27 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS27).1⟩, (fateS chkS27).2.1⟩
  · right
    have e : (DATA.getD (28 - 1) 0).toNat = TS 28 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS28).1⟩, (fateS chkS28).2.1⟩
  · right
    have e : (DATA.getD (29 - 1) 0).toNat = TS 29 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS29).1⟩, (fateS chkS29).2.1⟩
  · right
    have e : (DATA.getD (30 - 1) 0).toNat = TS 30 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS30).1⟩, (fateS chkS30).2.1⟩
  · right
    have e : (DATA.getD (31 - 1) 0).toNat = TS 31 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS31).1⟩, (fateS chkS31).2.1⟩
  · right
    have e : (DATA.getD (32 - 1) 0).toNat = TS 32 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS32).1⟩, (fateS chkS32).2.1⟩
  · right
    have e : (DATA.getD (33 - 1) 0).toNat = TS 33 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS33).1⟩, (fateS chkS33).2.1⟩
  · right
    have e : (DATA.getD (34 - 1) 0).toNat = TS 34 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS34).1⟩, (fateS chkS34).2.1⟩
  · right
    have e : (DATA.getD (35 - 1) 0).toNat = TS 35 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS35).1⟩, (fateS chkS35).2.1⟩
  · right
    have e : (DATA.getD (36 - 1) 0).toNat = TS 36 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS36).1⟩, (fateS chkS36).2.1⟩
  · right
    have e : (DATA.getD (37 - 1) 0).toNat = TS 37 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS37).1⟩, (fateS chkS37).2.1⟩
  · right
    have e : (DATA.getD (38 - 1) 0).toNat = TS 38 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS38).1⟩, (fateS chkS38).2.1⟩
  · right
    have e : (DATA.getD (39 - 1) 0).toNat = TS 39 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS39).1⟩, (fateS chkS39).2.1⟩
  · right
    have e : (DATA.getD (40 - 1) 0).toNat = TS 40 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS40).1⟩, (fateS chkS40).2.1⟩
  · right
    have e : (DATA.getD (41 - 1) 0).toNat = TS 41 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS41).1⟩, (fateS chkS41).2.1⟩
  · right
    have e : (DATA.getD (42 - 1) 0).toNat = TS 42 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS42).1⟩, (fateS chkS42).2.1⟩
  · right
    have e : (DATA.getD (43 - 1) 0).toNat = TS 43 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS43).1⟩, (fateS chkS43).2.1⟩
  · right
    have e : (DATA.getD (44 - 1) 0).toNat = TS 44 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS44).1⟩, (fateS chkS44).2.1⟩
  · right
    have e : (DATA.getD (45 - 1) 0).toNat = TS 45 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS45).1⟩, (fateS chkS45).2.1⟩
  · right
    have e : (DATA.getD (46 - 1) 0).toNat = TS 46 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS46).1⟩, (fateS chkS46).2.1⟩
  · right
    have e : (DATA.getD (47 - 1) 0).toNat = TS 47 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS47).1⟩, (fateS chkS47).2.1⟩
  · right
    have e : (DATA.getD (48 - 1) 0).toNat = TS 48 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS48).1⟩, (fateS chkS48).2.1⟩
  · right
    have e : (DATA.getD (49 - 1) 0).toNat = TS 49 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS49).1⟩, (fateS chkS49).2.1⟩
  · right
    have e : (DATA.getD (50 - 1) 0).toNat = TS 50 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS50).1⟩, (fateS chkS50).2.1⟩
  · right
    have e : (DATA.getD (51 - 1) 0).toNat = TS 51 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS51).1⟩, (fateS chkS51).2.1⟩
  · right
    have e : (DATA.getD (52 - 1) 0).toNat = TS 52 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS52).1⟩, (fateS chkS52).2.1⟩
  · right
    have e : (DATA.getD (53 - 1) 0).toNat = TS 53 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS53).1⟩, (fateS chkS53).2.1⟩
  · right
    have e : (DATA.getD (54 - 1) 0).toNat = TS 54 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS54).1⟩, (fateS chkS54).2.1⟩
  · right
    have e : (DATA.getD (55 - 1) 0).toNat = TS 55 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS55).1⟩, (fateS chkS55).2.1⟩
  · right
    have e : (DATA.getD (56 - 1) 0).toNat = TS 56 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS56).1⟩, (fateS chkS56).2.1⟩
  · right
    have e : (DATA.getD (57 - 1) 0).toNat = TS 57 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS57).1⟩, (fateS chkS57).2.1⟩
  · left; exact ⟨by decide, (gliderFactsS58).not_stab⟩
  · left; exact ⟨by decide, (gliderFactsS59).not_stab⟩
  · right
    have e : (DATA.getD (60 - 1) 0).toNat = TS 60 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS60).1⟩, (fateS chkS60).2.1⟩
  · right
    have e : (DATA.getD (61 - 1) 0).toNat = TS 61 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS61).1⟩, (fateS chkS61).2.1⟩
  · right
    have e : (DATA.getD (62 - 1) 0).toNat = TS 62 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS62).1⟩, (fateS chkS62).2.1⟩
  · right
    have e : (DATA.getD (63 - 1) 0).toNat = TS 63 := by decide
    rw [e]; exact ⟨by decide, ⟨_, (fateS chkS63).1⟩, (fateS chkS63).2.1⟩

/-- `sq 58`: a period-2 stationary part plus gliders that never interact; the configurations
are pairwise distinct. -/
theorem a089520_58 : StatPer (sq 58) 2 ∧ Function.Injective (run (sq 58)) :=
  ⟨(gliderFactsS58).statPer, run_injective_of (gliderFactsS58).not_stab⟩

/-- `sq 59`: a period-2 stationary part plus gliders that never interact; the configurations
are pairwise distinct. -/
theorem a089520_59 : StatPer (sq 59) 2 ∧ Function.Injective (run (sq 59)) :=
  ⟨(gliderFactsS59).statPer, run_injective_of (gliderFactsS59).not_stab⟩

/-- EXAMPLE: `a(2) = 0` (the block is still from the start) and `a(3) = 5` ("5th = 7th generation"). -/
theorem a089520_example : run (Life.sq 2) 1 = Life.sq 2 ∧ run (Life.sq 3) 7 = run (Life.sq 3) 5 := by
  refine ⟨?_, ?_⟩
  · have := (fateS chkS2).1.2 0 le_rfl; simpa [show pS 2 = 1 from rfl, run_zero] using this
  · have := (fateS chkS3).1.2 5 le_rfl; simpa [show pS 3 = 2 from rfl] using this

end OeisA089520
