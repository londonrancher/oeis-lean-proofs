import Mathlib.Tactic

/-!
# OEIS A358338: definitions and basic facts

`a 1 = 0` and `a n = |a (n - 1) - c|`, where `c` is the number of times `a (n - 1)` occurs
among `a 1, …, a (n - 1)`.  Equivalently, a walk on `{0, 1, 2, …}` started at `0` that, on its
`j`-th visit to `x`, moves to `|x - j|`.

The walk is encoded by `State`: the current position and the list of earlier positions (most
recent first).  `a n` is the position after `n - 1` jumps (OEIS offset `1`).
-/

namespace OeisA358338

/-- The current position and all positions strictly before it, most recent first. -/
structure State where
  position : ℕ
  earlier : List ℕ

/-- One step: if the walk is at `x` for the `j`-th time (`j` counts the current visit),
it moves to `|x - j|` (written `(x - j) + (j - x)` with truncated subtraction). -/
def step (s : State) : State :=
  let x := s.position
  let j := s.earlier.count x + 1
  ⟨(x - j) + (j - x), x :: s.earlier⟩

/-- The walk after `t` jumps. -/
def state : ℕ → State
  | 0 => ⟨0, []⟩
  | t + 1 => step (state t)

/-- OEIS A358338 with offset `1` (`a 1 = 0`); `a 0` is a junk value (equal to `a 1`). -/
def a (n : ℕ) : ℕ := (state (n - 1)).position

/-- Position at time `t` (so `a (t + 1) = pos t`). -/
def pos (t : ℕ) : ℕ := (state t).position

/-- Number of times `s < t` at which the walk was at `x`. -/
def dep (t : ℕ) (x : ℕ) : ℕ := (state t).earlier.count x

theorem a_eq_pos (t : ℕ) : a (t + 1) = pos t := rfl

theorem pos_zero : pos 0 = 0 := rfl

theorem dep_zero (x : ℕ) : dep 0 x = 0 := rfl

theorem dep_succ (t x : ℕ) : dep (t + 1) x = dep t x + if pos t = x then 1 else 0 := by
  unfold dep pos
  show (step (state t)).earlier.count x = _
  unfold step
  simp only [List.count_cons, beq_iff_eq]

theorem pos_succ (t : ℕ) :
    pos (t + 1) = (pos t - (dep t (pos t) + 1)) + ((dep t (pos t) + 1) - pos t) := rfl

theorem dep_mono {s t : ℕ} (h : s ≤ t) (x : ℕ) : dep s x ≤ dep t x := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [dep_succ]
    exact le_trans ih (Nat.le_add_right _ _)

theorem dep_lt {s t : ℕ} (h : s < t) : dep s (pos s) < dep t (pos s) := by
  have h1 : dep (s + 1) (pos s) = dep s (pos s) + 1 := by
    rw [dep_succ]; simp
  have h2 : dep (s + 1) (pos s) ≤ dep t (pos s) := dep_mono h (pos s)
  omega

theorem dep_eq_card (t x : ℕ) :
    dep t x = ((Finset.range t).filter fun s => pos s = x).card := by
  induction t with
  | zero => simp [dep_zero]
  | succ t ih =>
    rw [dep_succ, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hx
    · rw [Finset.card_insert_of_notMem]
      simp
    · rfl

/-- Number of arrivals at `x` among the first `t` jumps. -/
def arr (t x : ℕ) : ℕ := ((Finset.range t).filter fun s => pos (s + 1) = x).card

theorem arr_succ (t x : ℕ) : arr (t + 1) x = arr t x + if pos (t + 1) = x then 1 else 0 := by
  unfold arr
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hx
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

theorem arr_add (t x : ℕ) : arr t x + (if x = 0 then 1 else 0) = dep (t + 1) x := by
  induction t with
  | zero =>
    rw [dep_succ, dep_zero, pos_zero]
    simp only [arr, Finset.range_zero, Finset.filter_empty, Finset.card_empty, eq_comm]
  | succ t ih =>
    rw [arr_succ, dep_succ (t + 1) x, ← ih]
    omega

/-- Every departure number below `dep T y` was made at some earlier time. -/
theorem dep_step_exists (T y j : ℕ) (h : j < dep T y) :
    ∃ s, s < T ∧ pos s = y ∧ dep s y = j := by
  induction T with
  | zero => simp [dep_zero] at h
  | succ T ih =>
    have hs := dep_succ T y
    by_cases hj : j < dep T y
    · obtain ⟨s, h1, h2, h3⟩ := ih hj
      exact ⟨s, by omega, h2, h3⟩
    · by_cases hp : pos T = y
      · simp only [hp, ↓reduceIte] at hs
        exact ⟨T, by omega, hp, by omega⟩
      · simp only [hp, ↓reduceIte] at hs
        omega

/-- The number of jumps equals the total number of departures over any range of sites that
contains every position visited before time `t`. -/
theorem sum_dep (t X : ℕ) (h : ∀ s, s < t → pos s < X) :
    ∑ x ∈ Finset.range X, dep t x = t := by
  have hmem : ∀ s ∈ Finset.range t, pos s ∈ Finset.range X := by
    intro s hs
    rw [Finset.mem_range] at hs ⊢
    exact h s hs
  have := Finset.card_eq_sum_card_fiberwise hmem
  rw [Finset.card_range] at this
  rw [Finset.sum_congr rfl (fun x _ => dep_eq_card t x)]
  exact this.symm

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

/-- The OEIS recurrence: for `n ≥ 1`, `a (n + 1) = |a n - c|` where `c` is the number of
`i ∈ [1, n]` with `a i = a n`. -/
theorem a_rec (n : ℕ) (hn : 1 ≤ n) :
    (a (n + 1) : ℤ) = |(a n : ℤ) - (((List.range' 1 n).map a).count (a n) : ℤ)| := by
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
  push_cast
  rcases le_or_gt (pos t) (dep t (pos t) + 1) with h | h
  · rw [abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_pos (by omega)]
    omega

/-- The first 40 terms, as listed in the OEIS entry. -/
theorem a_values : (List.range' 1 40).map a =
    [0, 1, 0, 2, 1, 1, 2, 0, 3, 2, 1, 3, 1, 4, 3, 0, 4, 2, 2, 3, 1, 5, 4, 1, 6, 5, 3, 2, 4, 0,
      5, 2, 5, 1, 7, 6, 4, 1, 8, 7] := by
  decide +kernel

end OeisA358338
