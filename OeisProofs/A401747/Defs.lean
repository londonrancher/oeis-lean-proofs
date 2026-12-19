import Mathlib.Tactic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Range
import Mathlib.Data.List.Count
import Mathlib.Data.List.Nodup

/-!
# Return times for the walk of OEIS A401747

The walk lives on the cells `0, 1, 2, …` and starts at `0`; the start counts as a visit.
On its `j`-th visit to `x` (`j` = number of earlier times at `x`, plus `1`) it jumps to
`x - j` if `j ≤ x`, and to `j - x - 1` otherwise.  `a n` is the number of jumps until the
`n`-th return to `0`.

The first block of definitions (`State`, `step`, `state`, `zeroTimes`, `a`) is the
user-facing specification.  Auxiliary notions use integer coordinates.
-/

namespace OeisA401747

/-- The current position and all positions strictly before it, most recent first. -/
structure State where
  position : ℕ
  earlier : List ℕ

/-- One jump. The visit number `j` includes the current visit. -/
def step (s : State) : State :=
  let x := s.position
  let j := s.earlier.count x + 1
  ⟨if j ≤ x then x - j else j - x - 1, x :: s.earlier⟩

/-- The walk after the indicated number of jumps. -/
def state : ℕ → State
  | 0 => ⟨0, []⟩
  | t + 1 => step (state t)

/-- Times at zero through the given bound, including the initial time `0`. -/
def zeroTimes (bound : ℕ) : List ℕ :=
  (List.range (bound + 1)).filter fun t => (state t).position == 0

/-- The `n`-th return time, or `none` if it exceeds `n (n + 1) / 2`.
Index `0` gives the initial time. -/
def a (n : ℕ) : Option ℕ :=
  (zeroTimes (n * (n + 1) / 2))[n]?

/-- Sanity check against the OEIS data `a(1..20)`. -/
theorem a_values :
    (List.range 20).map (fun k => a (k + 1)) =
      [some 1, some 3, some 6, some 9, some 15, some 21, some 25, some 31, some 45, some 51,
        some 66, some 76, some 87, some 105, some 110, some 120, some 148, some 171,
        some 183, some 199] := by
  decide +kernel

/-! ## Auxiliary notions (integer coordinates) -/

/-- Position at time `t`, as an integer. -/
def pos (t : ℕ) : ℤ := ((state t).position : ℤ)

/-- Number of times `s < t` at which the walk was at `x` (departures from `x` before `t`). -/
def dep (t : ℕ) (x : ℤ) : ℕ := ((state t).earlier.map (fun k : ℕ => (k : ℤ))).count x

/-- Maximal number of departures from `x` before the `n`-th return. -/
def cap (n : ℕ) (x : ℤ) : ℤ := (n : ℤ) - x

/-- Reverse index of the jump made at time `s`: `j = n - x - ri`. -/
def ri (n s : ℕ) : ℤ := cap n (pos s) - 1 - (dep s (pos s) : ℤ)

/-- Number of arrivals at `x` among the first `t` jumps. -/
def arr (t : ℕ) (x : ℤ) : ℕ := ((Finset.range t).filter fun s => pos (s + 1) = x).card

/-- All of the first `t` jumps respect the caps for stage `n`. -/
def Within (n t : ℕ) : Prop := ∀ s, s < t → 0 ≤ ri n s

theorem pos_zero : pos 0 = 0 := rfl

theorem pos_nonneg (t : ℕ) : 0 ≤ pos t := Int.natCast_nonneg _

theorem dep_zero (x : ℤ) : dep 0 x = 0 := rfl

theorem dep_succ (t : ℕ) (x : ℤ) :
    dep (t + 1) x = dep t x + if pos t = x then 1 else 0 := by
  unfold dep pos
  show ((step (state t)).earlier.map (fun k : ℕ => (k : ℤ))).count x = _
  unfold step
  simp only [List.map_cons, List.count_cons, beq_iff_eq]

theorem dep_pos (t : ℕ) : dep t (pos t) = (state t).earlier.count (state t).position := by
  unfold dep pos
  exact List.count_map_of_injective _ _ (fun a b h => by exact_mod_cast h) _

theorem pos_succ (t : ℕ) :
    pos (t + 1) = if (dep t (pos t) : ℤ) + 1 ≤ pos t then pos t - ((dep t (pos t) : ℤ) + 1)
      else ((dep t (pos t) : ℤ) + 1) - pos t - 1 := by
  rw [dep_pos]
  unfold pos
  show ((step (state t)).position : ℤ) = _
  unfold step
  simp only
  split_ifs with h1 h2 h2 <;> omega

theorem dep_mono {s t : ℕ} (h : s ≤ t) (x : ℤ) : dep s x ≤ dep t x := by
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

theorem dep_eq_card (t : ℕ) (x : ℤ) :
    dep t x = ((Finset.range t).filter fun s => pos s = x).card := by
  induction t with
  | zero => simp [dep_zero]
  | succ t ih =>
    rw [dep_succ, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hx
    · rw [Finset.card_insert_of_notMem]
      simp
    · rfl

theorem arr_succ (t : ℕ) (x : ℤ) :
    arr (t + 1) x = arr t x + if pos (t + 1) = x then 1 else 0 := by
  unfold arr
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hx
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

theorem arr_add (t : ℕ) (x : ℤ) : arr t x + (if x = 0 then 1 else 0) = dep (t + 1) x := by
  induction t with
  | zero =>
    rw [dep_succ, dep_zero, pos_zero]
    simp only [arr, Finset.range_zero, Finset.filter_empty, Finset.card_empty, eq_comm]
  | succ t ih =>
    rw [arr_succ, dep_succ (t + 1) x, ← ih]
    omega

/-- Landing site in terms of the reverse index. -/
theorem pos_succ_ri (n s : ℕ) :
    pos (s + 1) = if (n : ℤ) - 2 * pos s ≤ ri n s then 2 * pos s - n + ri n s
      else (n : ℤ) - 2 * pos s - ri n s - 1 := by
  rw [pos_succ]
  unfold ri cap
  split_ifs <;> omega

/-- The landing site and the reverse index determine the jump. -/
theorem ri_inj (n s s' : ℕ) (h1 : pos (s + 1) = pos (s' + 1)) (h2 : ri n s = ri n s') :
    s = s' := by
  have e1 := pos_succ_ri n s
  have e2 := pos_succ_ri n s'
  have hp : pos s = pos s' := by
    split_ifs at e1 e2 <;> omega
  have hd : (dep s (pos s) : ℤ) = (dep s' (pos s) : ℤ) := by
    unfold ri at h2
    rw [← hp] at h2
    omega
  have hd' : dep s (pos s) = dep s' (pos s) := by exact_mod_cast hd
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · have := dep_lt hlt
    omega
  · exact heq
  · have := dep_lt hgt
    rw [← hp] at this
    omega

/-- A nonnegative reverse index is below the cap of the landing site. -/
theorem ri_range (n s : ℕ) (h : 0 ≤ ri n s) : ri n s < cap n (pos (s + 1)) := by
  have e1 := pos_succ_ri n s
  have hk : (0 : ℤ) ≤ (dep s (pos s) : ℤ) := Int.natCast_nonneg _
  have hp := pos_nonneg s
  have h0 : 0 ≤ ri n s := h
  generalize pos (s + 1) = u at e1 ⊢
  unfold ri at h0 e1 ⊢
  unfold cap at h0 e1 ⊢
  split_ifs at e1 <;> omega

end OeisA401747
