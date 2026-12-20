import OeisProofs.Rows.Per
import OeisProofs.Rows.G56
import Mathlib.Tactic.IntervalCases

/-!
# A152389: number of steps for a row of `n` cells to stabilize

OEIS A152389 (offset 0): "Number of steps in Conway's Game of Life for a row of n cells to
stabilize", where stabilized means: a (possibly empty) periodic component plus zero or more
spaceships that never interact. DATA: `a(0..62)`.

* `a152389_periodic`: for every `n ≤ 62` except `56`, the row becomes periodic (no spaceships ever
  appear, since it is eventually periodic) and `a(n)` is the least `T` such that the evolution is
  periodic from generation `T` on: `(∃ p, Stab (row n) (a n) p) ∧ ∀ T' q, Stab (row n) T' q → a n ≤ T'`.
  (For a pattern that is eventually periodic, "stabilized at `T`" is the same as "periodic from
  `T`", because a spaceship would move away and prevent eventual periodicity.)
* `a152389_56`: at generation `a(56) = 246` the row of 56 cells is a period-2 stationary part plus
  4 gliders that never interact (`gliderFacts56`), and it is never eventually periodic. That no
  earlier generation already has such a form is proved in `OeisProofs/A152389/Least56.lean`
  (`Life.Rows.A56.a152389_56_least`), for stabilization with spaceships of period 4 (gliders).
-/

namespace OeisA152389

open Life Life.Rows

/-- The DATA of the OEIS entry, `a(0..62)`. -/
def DATA : List ℕ := [0, 1, 1, 0, 2, 6, 12, 14, 48, 20, 2, 15, 15, 24, 28, 40, 32, 24, 20, 25, 20, 19, 35, 30, 28,
  93, 24, 28, 33, 36, 103, 148, 60, 580, 42, 57, 91, 106, 262, 276, 49, 209, 57, 52, 56, 97, 54,
  168, 194, 811, 103, 52, 52, 83, 57, 79, 246, 416, 62, 62, 312, 115, 116]

theorem a152389_periodic : ∀ n, n ≤ 62 → n ≠ 56 →
    (∃ p, Stab (row n) (DATA.getD n 0) p) ∧ ∀ T' q, Stab (row n) T' q → DATA.getD n 0 ≤ T' := by
  intro n h1 h2
  interval_cases n <;> simp at h2
  · exact ⟨⟨_, (perFate chk0).1⟩, (perFate chk0).2.1⟩
  · exact ⟨⟨_, (perFate chk1).1⟩, (perFate chk1).2.1⟩
  · exact ⟨⟨_, (perFate chk2).1⟩, (perFate chk2).2.1⟩
  · exact ⟨⟨_, (perFate chk3).1⟩, (perFate chk3).2.1⟩
  · exact ⟨⟨_, (perFate chk4).1⟩, (perFate chk4).2.1⟩
  · exact ⟨⟨_, (perFate chk5).1⟩, (perFate chk5).2.1⟩
  · exact ⟨⟨_, (perFate chk6).1⟩, (perFate chk6).2.1⟩
  · exact ⟨⟨_, (perFate chk7).1⟩, (perFate chk7).2.1⟩
  · exact ⟨⟨_, (perFate chk8).1⟩, (perFate chk8).2.1⟩
  · exact ⟨⟨_, (perFate chk9).1⟩, (perFate chk9).2.1⟩
  · exact ⟨⟨_, (perFate chk10).1⟩, (perFate chk10).2.1⟩
  · exact ⟨⟨_, (perFate chk11).1⟩, (perFate chk11).2.1⟩
  · exact ⟨⟨_, (perFate chk12).1⟩, (perFate chk12).2.1⟩
  · exact ⟨⟨_, (perFate chk13).1⟩, (perFate chk13).2.1⟩
  · exact ⟨⟨_, (perFate chk14).1⟩, (perFate chk14).2.1⟩
  · exact ⟨⟨_, (perFate chk15).1⟩, (perFate chk15).2.1⟩
  · exact ⟨⟨_, (perFate chk16).1⟩, (perFate chk16).2.1⟩
  · exact ⟨⟨_, (perFate chk17).1⟩, (perFate chk17).2.1⟩
  · exact ⟨⟨_, (perFate chk18).1⟩, (perFate chk18).2.1⟩
  · exact ⟨⟨_, (perFate chk19).1⟩, (perFate chk19).2.1⟩
  · exact ⟨⟨_, (perFate chk20).1⟩, (perFate chk20).2.1⟩
  · exact ⟨⟨_, (perFate chk21).1⟩, (perFate chk21).2.1⟩
  · exact ⟨⟨_, (perFate chk22).1⟩, (perFate chk22).2.1⟩
  · exact ⟨⟨_, (perFate chk23).1⟩, (perFate chk23).2.1⟩
  · exact ⟨⟨_, (perFate chk24).1⟩, (perFate chk24).2.1⟩
  · exact ⟨⟨_, (perFate chk25).1⟩, (perFate chk25).2.1⟩
  · exact ⟨⟨_, (perFate chk26).1⟩, (perFate chk26).2.1⟩
  · exact ⟨⟨_, (perFate chk27).1⟩, (perFate chk27).2.1⟩
  · exact ⟨⟨_, (perFate chk28).1⟩, (perFate chk28).2.1⟩
  · exact ⟨⟨_, (perFate chk29).1⟩, (perFate chk29).2.1⟩
  · exact ⟨⟨_, (perFate chk30).1⟩, (perFate chk30).2.1⟩
  · exact ⟨⟨_, (perFate chk31).1⟩, (perFate chk31).2.1⟩
  · exact ⟨⟨_, (perFate chk32).1⟩, (perFate chk32).2.1⟩
  · exact ⟨⟨_, (perFate chk33).1⟩, (perFate chk33).2.1⟩
  · exact ⟨⟨_, (perFate chk34).1⟩, (perFate chk34).2.1⟩
  · exact ⟨⟨_, (perFate chk35).1⟩, (perFate chk35).2.1⟩
  · exact ⟨⟨_, (perFate chk36).1⟩, (perFate chk36).2.1⟩
  · exact ⟨⟨_, (perFate chk37).1⟩, (perFate chk37).2.1⟩
  · exact ⟨⟨_, (perFate chk38).1⟩, (perFate chk38).2.1⟩
  · exact ⟨⟨_, (perFate chk39).1⟩, (perFate chk39).2.1⟩
  · exact ⟨⟨_, (perFate chk40).1⟩, (perFate chk40).2.1⟩
  · exact ⟨⟨_, (perFate chk41).1⟩, (perFate chk41).2.1⟩
  · exact ⟨⟨_, (perFate chk42).1⟩, (perFate chk42).2.1⟩
  · exact ⟨⟨_, (perFate chk43).1⟩, (perFate chk43).2.1⟩
  · exact ⟨⟨_, (perFate chk44).1⟩, (perFate chk44).2.1⟩
  · exact ⟨⟨_, (perFate chk45).1⟩, (perFate chk45).2.1⟩
  · exact ⟨⟨_, (perFate chk46).1⟩, (perFate chk46).2.1⟩
  · exact ⟨⟨_, (perFate chk47).1⟩, (perFate chk47).2.1⟩
  · exact ⟨⟨_, (perFate chk48).1⟩, (perFate chk48).2.1⟩
  · exact ⟨⟨_, (perFate chk49).1⟩, (perFate chk49).2.1⟩
  · exact ⟨⟨_, (perFate chk50).1⟩, (perFate chk50).2.1⟩
  · exact ⟨⟨_, (perFate chk51).1⟩, (perFate chk51).2.1⟩
  · exact ⟨⟨_, (perFate chk52).1⟩, (perFate chk52).2.1⟩
  · exact ⟨⟨_, (perFate chk53).1⟩, (perFate chk53).2.1⟩
  · exact ⟨⟨_, (perFate chk54).1⟩, (perFate chk54).2.1⟩
  · exact ⟨⟨_, (perFate chk55).1⟩, (perFate chk55).2.1⟩
  · exact ⟨⟨_, (perFate chk57).1⟩, (perFate chk57).2.1⟩
  · exact ⟨⟨_, (perFate chk58).1⟩, (perFate chk58).2.1⟩
  · exact ⟨⟨_, (perFate chk59).1⟩, (perFate chk59).2.1⟩
  · exact ⟨⟨_, (perFate chk60).1⟩, (perFate chk60).2.1⟩
  · exact ⟨⟨_, (perFate chk61).1⟩, (perFate chk61).2.1⟩
  · exact ⟨⟨_, (perFate chk62).1⟩, (perFate chk62).2.1⟩

theorem a152389_56 : DATA.getD 56 0 = 246 ∧ GliderRow (row 56) 246 g56_0 gs56 ∧ StatPer (row 56) 2 ∧
    ∀ T q, ¬ Stab (row 56) T q :=
  ⟨rfl, gliderFacts56, gliderFacts56.statPer, gliderFacts56.not_stab⟩

end OeisA152389
