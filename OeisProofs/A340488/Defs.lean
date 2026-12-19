import Mathlib.Tactic

/-!
# OEIS A340488: definitions and basic facts

`a 1 = 0` and `a (n + 1) = a n XOR y n`, where `y n` is the number of `m < n` with
`a m = a n` (Ian Hutchinson, Jan 09 2021).

The sequence is encoded by `State`: the current value and the list of earlier values (most
recent first).  `a n` is the value after `n - 1` steps (OEIS offset `1`).

Equivalently this is a rotor walk on `ℕ`: on its `i`-th departure (`i = 0, 1, 2, …`) from a
vertex `x`, the walk moves to `x XOR i`.
-/

namespace OeisA340488

/-- The current value and all values strictly before it, most recent first. -/
structure State where
  position : ℕ
  earlier : List ℕ

/-- One step: if the current value `x` occurred `y` times before, the next value is
`x XOR y`. -/
def step (s : State) : State :=
  let x := s.position
  let y := s.earlier.count x
  ⟨x ^^^ y, x :: s.earlier⟩

/-- The state after `t` steps. -/
def state : ℕ → State
  | 0 => ⟨0, []⟩
  | t + 1 => step (state t)

/-- OEIS A340488 with offset `1` (`a 1 = 0`); `a 0` is a junk value (equal to `a 1`). -/
def a (n : ℕ) : ℕ := (state (n - 1)).position

/-- Value at time `t` (so `a (t + 1) = pos t`). -/
def pos (t : ℕ) : ℕ := (state t).position

/-- Number of times `s < t` with `pos s = x` (= number of departures from `x` before `t`). -/
def dep (t : ℕ) (x : ℕ) : ℕ := (state t).earlier.count x

theorem a_eq_pos (t : ℕ) : a (t + 1) = pos t := rfl

theorem pos_zero : pos 0 = 0 := rfl

theorem dep_zero (x : ℕ) : dep 0 x = 0 := rfl

theorem dep_succ (t : ℕ) (x : ℕ) : dep (t + 1) x = dep t x + if pos t = x then 1 else 0 := by
  unfold dep pos
  show (step (state t)).earlier.count x = _
  unfold step
  simp only [List.count_cons, beq_iff_eq]

theorem pos_succ (t : ℕ) : pos (t + 1) = pos t ^^^ dep t (pos t) := rfl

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

/-- The first `t` terms `a 1, …, a t` are `pos 0, …, pos (t - 1)`. -/
theorem map_a_eq (t : ℕ) : (List.range' 1 t).map a = (List.range t).map pos := by
  rw [List.range_eq_range', List.range'_eq_map_range, List.range'_eq_map_range,
    List.map_map, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  show a (1 + i) = pos (0 + i)
  rw [show 1 + i = i + 1 by omega, a_eq_pos, Nat.zero_add]

/-- `dep t v` is the number of occurrences of `v` among the first `t` terms. -/
theorem count_eq_dep (t v : ℕ) : ((List.range' 1 t).map a).count v = dep t v := by
  rw [map_a_eq]
  unfold dep
  rw [earlier_eq, List.count_reverse]

theorem a_one : a 1 = 0 := rfl

/-- The OEIS recurrence: for `n ≥ 1`, `a (n + 1) = a n XOR y`, where `y` is the number of
`m ∈ [1, n - 1]` with `a m = a n`. -/
theorem a_rec (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = a n ^^^ ((List.range' 1 (n - 1)).map a).count (a n) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [show t + 1 - 1 = t by omega, count_eq_dep, a_eq_pos, a_eq_pos, pos_succ]

/-- The first 40 terms, as listed in the OEIS entry. -/
theorem a_values : (List.range' 1 40).map a =
    [0, 0, 1, 1, 0, 2, 2, 3, 3, 2, 0, 3, 1, 3, 0, 4, 4, 5, 5, 4,
     6, 6, 7, 7, 6, 4, 7, 5, 7, 4, 0, 5, 6, 5, 1, 2, 1, 5, 0, 6] := by
  decide +kernel

/-! ## General facts about the walk -/

theorem dep_mono (t n v : ℕ) : dep t v ≤ dep (t + n) v := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, dep_succ]; omega

/-- A vertex that is not visited during `[t, t + n)` keeps its count. -/
theorem dep_frame (t n v : ℕ) (h : ∀ i, i < n → pos (t + i) ≠ v) : dep (t + n) v = dep t v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, dep_succ, ih (fun i hi => h i (by omega))]
    simp [h n (by omega)]

end OeisA340488
