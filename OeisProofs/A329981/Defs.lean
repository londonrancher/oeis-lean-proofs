import Mathlib.Tactic

/-!
# OEIS A329981: definitions and basic facts

`a 1 = 0` and, for `n ≥ 1`, `a (n + 1) = ⌊k / 3⌋`, where `k` is the number of terms equal to
`a n` among `a 1, …, a n` (so `k` counts `a n` itself).

The sequence is encoded by `State`: the current value and the list of earlier values (most
recent first).  `a n` is the value after `n - 1` steps (OEIS offset `1`).
-/

namespace OeisA329981

/-- The current value and all values strictly before it, most recent first. -/
structure State where
  position : ℕ
  earlier : List ℕ

/-- One step: if the current value `x` occurs for the `k`-th time (`k` counts the current
occurrence), the next value is `k / 3`. -/
def step (s : State) : State :=
  let x := s.position
  let k := s.earlier.count x + 1
  ⟨k / 3, x :: s.earlier⟩

/-- The state after `t` steps. -/
def state : ℕ → State
  | 0 => ⟨0, []⟩
  | t + 1 => step (state t)

/-- OEIS A329981 with offset `1` (`a 1 = 0`); `a 0` is a junk value (equal to `a 1`). -/
def a (n : ℕ) : ℕ := (state (n - 1)).position

/-- Value at time `t` (so `a (t + 1) = pos t`). -/
def pos (t : ℕ) : ℕ := (state t).position

/-- Number of times `s < t` with `pos s = x`. -/
def dep (t : ℕ) (x : ℕ) : ℕ := (state t).earlier.count x

theorem a_eq_pos (t : ℕ) : a (t + 1) = pos t := rfl

theorem pos_zero : pos 0 = 0 := rfl

theorem dep_zero (x : ℕ) : dep 0 x = 0 := rfl

theorem dep_succ (t : ℕ) (x : ℕ) : dep (t + 1) x = dep t x + if pos t = x then 1 else 0 := by
  unfold dep pos
  show (step (state t)).earlier.count x = _
  unfold step
  simp only [List.count_cons, beq_iff_eq]

theorem pos_succ (t : ℕ) : pos (t + 1) = (dep t (pos t) + 1) / 3 := rfl

/-! ## Faithfulness: the defining recurrence and the first terms -/

theorem earlier_eq (t : ℕ) : (state t).earlier = ((List.range t).map pos).reverse := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show (step (state t)).earlier = _
    unfold step
    simp only
    rw [ih, List.range_succ, List.map_append, List.reverse_append]
    rfl

theorem a_one : a 1 = 0 := rfl

/-- The OEIS recurrence: for `n ≥ 1`, `a (n + 1) = ⌊k / 3⌋` where `k` is the number of
`i ∈ [1, n]` with `a i = a n`. -/
theorem a_rec (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = ((List.range' 1 n).map a).count (a n) / 3 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  have hl : (List.range' 1 (t + 1)).map a = (List.range (t + 1)).map pos := by
    rw [List.range_eq_range', List.range'_eq_map_range, List.range'_eq_map_range,
      List.map_map, List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    show a (1 + i) = pos (0 + i)
    rw [show 1 + i = i + 1 by omega, a_eq_pos, Nat.zero_add]
  rw [hl, a_eq_pos, a_eq_pos, List.range_succ, List.map_append, List.count_append]
  have hc : ((List.range t).map pos).count (pos t) = dep t (pos t) := by
    unfold dep
    rw [earlier_eq, List.count_reverse]
  rw [hc, pos_succ]
  simp only [List.map_cons, List.map_nil, List.count_singleton_self]

/-- The first 40 terms, as listed in the OEIS entry. -/
theorem a_values : (List.range' 1 40).map a =
    [0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 2, 0, 2, 0, 2, 1, 2, 1, 2,
     1, 3, 0, 2, 2, 2, 2, 3, 0, 3, 1, 3, 1, 3, 1, 4, 0, 3, 2, 3] := by
  decide +kernel

end OeisA329981
