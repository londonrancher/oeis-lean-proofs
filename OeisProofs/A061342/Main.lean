import OeisProofs.Rows.Per
import OeisProofs.Rows.Glider
import Mathlib.Tactic.IntervalCases

/-!
# A061342: period of the stationary component of a row of `n` cells

OEIS A061342 (offset 1): "Period of the stationary component of the pattern which a row of n cells
becomes in Conway's Game of Life." DATA: `a(1..87)`.

* `a061342_statPer : ∀ n, 1 ≤ n → n ≤ 87 → StatPer (row n) (DATA.getD (n - 1) 0)`: the row of `n`
  cells eventually consists of a configuration of least period `a(n)` together with finitely many
  nonempty gliders that never interact with it or with each other.
* `a061342_unique`: `StatPer (row n) q → q = a(n)` (the period is well defined).
* For the 78 values of `n ≤ 87` other than `56, 71, 72, 75, 78, 82, 85, 86, 87`, the whole pattern
  is eventually periodic with exact pre-period `T n` and least period `a(n)` (`a061342_exact`); for
  the other nine there are no further gliders than four, the stationary part has period 2, and the
  pattern is never eventually periodic (`a061342_gliders`).
-/

namespace OeisA061342

open Life Life.Rows

/-- The DATA of the OEIS entry, `a(1..87)`. -/
def DATA : List ℕ := [1, 1, 2, 1, 2, 1, 1, 1, 2, 15, 2, 1, 2, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2,
  1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2,
  1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2]

theorem a061342_statPer : ∀ n, 1 ≤ n → n ≤ 87 → StatPer (row n) (DATA.getD (n - 1) 0) := by
  intro n h1 h2
  interval_cases n
  · exact perStatPer chk1
  · exact perStatPer chk2
  · exact perStatPer chk3
  · exact perStatPer chk4
  · exact perStatPer chk5
  · exact perStatPer chk6
  · exact perStatPer chk7
  · exact perStatPer chk8
  · exact perStatPer chk9
  · exact perStatPer chk10
  · exact perStatPer chk11
  · exact perStatPer chk12
  · exact perStatPer chk13
  · exact perStatPer chk14
  · exact perStatPer chk15
  · exact perStatPer chk16
  · exact perStatPer chk17
  · exact perStatPer chk18
  · exact perStatPer chk19
  · exact perStatPer chk20
  · exact perStatPer chk21
  · exact perStatPer chk22
  · exact perStatPer chk23
  · exact perStatPer chk24
  · exact perStatPer chk25
  · exact perStatPer chk26
  · exact perStatPer chk27
  · exact perStatPer chk28
  · exact perStatPer chk29
  · exact perStatPer chk30
  · exact perStatPer chk31
  · exact perStatPer chk32
  · exact perStatPer chk33
  · exact perStatPer chk34
  · exact perStatPer chk35
  · exact perStatPer chk36
  · exact perStatPer chk37
  · exact perStatPer chk38
  · exact perStatPer chk39
  · exact perStatPer chk40
  · exact perStatPer chk41
  · exact perStatPer chk42
  · exact perStatPer chk43
  · exact perStatPer chk44
  · exact perStatPer chk45
  · exact perStatPer chk46
  · exact perStatPer chk47
  · exact perStatPer chk48
  · exact perStatPer chk49
  · exact perStatPer chk50
  · exact perStatPer chk51
  · exact perStatPer chk52
  · exact perStatPer chk53
  · exact perStatPer chk54
  · exact perStatPer chk55
  · exact (gliderFacts56).statPer
  · exact perStatPer chk57
  · exact perStatPer chk58
  · exact perStatPer chk59
  · exact perStatPer chk60
  · exact perStatPer chk61
  · exact perStatPer chk62
  · exact perStatPer chk63
  · exact perStatPer chk64
  · exact perStatPer chk65
  · exact perStatPer chk66
  · exact perStatPer chk67
  · exact perStatPer chk68
  · exact perStatPer chk69
  · exact perStatPer chk70
  · exact (gliderFacts71).statPer
  · exact (gliderFacts72).statPer
  · exact perStatPer chk73
  · exact perStatPer chk74
  · exact (gliderFacts75).statPer
  · exact perStatPer chk76
  · exact perStatPer chk77
  · exact (gliderFacts78).statPer
  · exact perStatPer chk79
  · exact perStatPer chk80
  · exact perStatPer chk81
  · exact (gliderFacts82).statPer
  · exact perStatPer chk83
  · exact perStatPer chk84
  · exact (gliderFacts85).statPer
  · exact (gliderFacts86).statPer
  · exact (gliderFacts87).statPer

theorem a061342_unique {n q : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 87) (h : StatPer (row n) q) :
    q = DATA.getD (n - 1) 0 :=
  statPer_unique h (a061342_statPer n h1 h2)

/-- The rows without gliders: exact eventual periodicity of the whole pattern. -/
theorem a061342_exact : ∀ n, 1 ≤ n → n ≤ 87 → n ∉ [56, 71, 72, 75, 78, 82, 85, 86, 87] →
    Stab (row n) (T n) (DATA.getD (n - 1) 0) ∧ (∀ T' q, Stab (row n) T' q → T n ≤ T') ∧
      (∀ T' q, Stab (row n) T' q → DATA.getD (n - 1) 0 ≤ q) := by
  intro n h1 h2 hn
  interval_cases n <;> simp at hn
  · exact perFate chk1
  · exact perFate chk2
  · exact perFate chk3
  · exact perFate chk4
  · exact perFate chk5
  · exact perFate chk6
  · exact perFate chk7
  · exact perFate chk8
  · exact perFate chk9
  · exact perFate chk10
  · exact perFate chk11
  · exact perFate chk12
  · exact perFate chk13
  · exact perFate chk14
  · exact perFate chk15
  · exact perFate chk16
  · exact perFate chk17
  · exact perFate chk18
  · exact perFate chk19
  · exact perFate chk20
  · exact perFate chk21
  · exact perFate chk22
  · exact perFate chk23
  · exact perFate chk24
  · exact perFate chk25
  · exact perFate chk26
  · exact perFate chk27
  · exact perFate chk28
  · exact perFate chk29
  · exact perFate chk30
  · exact perFate chk31
  · exact perFate chk32
  · exact perFate chk33
  · exact perFate chk34
  · exact perFate chk35
  · exact perFate chk36
  · exact perFate chk37
  · exact perFate chk38
  · exact perFate chk39
  · exact perFate chk40
  · exact perFate chk41
  · exact perFate chk42
  · exact perFate chk43
  · exact perFate chk44
  · exact perFate chk45
  · exact perFate chk46
  · exact perFate chk47
  · exact perFate chk48
  · exact perFate chk49
  · exact perFate chk50
  · exact perFate chk51
  · exact perFate chk52
  · exact perFate chk53
  · exact perFate chk54
  · exact perFate chk55
  · exact perFate chk57
  · exact perFate chk58
  · exact perFate chk59
  · exact perFate chk60
  · exact perFate chk61
  · exact perFate chk62
  · exact perFate chk63
  · exact perFate chk64
  · exact perFate chk65
  · exact perFate chk66
  · exact perFate chk67
  · exact perFate chk68
  · exact perFate chk69
  · exact perFate chk70
  · exact perFate chk73
  · exact perFate chk74
  · exact perFate chk76
  · exact perFate chk77
  · exact perFate chk79
  · exact perFate chk80
  · exact perFate chk81
  · exact perFate chk83
  · exact perFate chk84

/-- The rows with gliders: never eventually periodic. -/
theorem a061342_gliders : ∀ n ∈ [56, 71, 72, 75, 78, 82, 85, 86, 87], ∀ T q, ¬ Stab (row n) T q := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [(gliderFacts56).not_stab, (gliderFacts71).not_stab, (gliderFacts72).not_stab, (gliderFacts75).not_stab, (gliderFacts78).not_stab, (gliderFacts82).not_stab, (gliderFacts85).not_stab, (gliderFacts86).not_stab, (gliderFacts87).not_stab]

end OeisA061342
