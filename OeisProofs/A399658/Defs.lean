import Mathlib.Tactic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Range
import Mathlib.Data.List.Count
import Mathlib.Data.List.Nodup

/-!
# Return times for a walk with jumps determined by visit counts (OEIS A399658)

The first block of definitions (`State`, `step`, `state`, `zeroTimes`, `a`) is copied
verbatim from `FormalConjectures/OEIS/399658.lean` so that the results here are about
the same objects as the open statement there.
-/

namespace OeisA399658

/-- The current position and all positions strictly before it, most recent first. -/
structure State where
  position : ℤ
  earlier : List ℤ

/-- The visit number includes the current visit. A jump from zero goes right. -/
def step (s : State) : State :=
  let x := s.position
  let j : ℤ := (s.earlier.count x : ℤ) + 1
  ⟨if 0 < x then x - j else x + j, x :: s.earlier⟩

/-- The walk after the indicated number of jumps. -/
def state : ℕ → State
  | 0 => ⟨0, []⟩
  | t + 1 => step (state t)

/-- Times at zero through the given bound, including the initial time $0$. -/
def zeroTimes (bound : ℕ) : List ℕ :=
  (List.range (bound + 1)).filter fun t => (state t).position == 0

/-- The $n$th return time, or `none` if it exceeds Ferudun's bound $n(n+1)$.
Index $0$ gives the initial time. -/
def a (n : ℕ) : Option ℕ :=
  (zeroTimes (n * (n + 1)))[n]?

/-! ## Auxiliary notions -/

/-- Position at time `t`. -/
def pos (t : ℕ) : ℤ := (state t).position

/-- Number of times `s < t` at which the walk was at `x` (departures from `x` before `t`). -/
def dep (t : ℕ) (x : ℤ) : ℕ := (state t).earlier.count x

/-- Maximal number of departures from `x` before the `n`-th return. -/
def cap (n : ℕ) (x : ℤ) : ℤ := if 0 < x then (n : ℤ) + 1 - x else (n : ℤ) + x

/-- Exit index, counted from the last allowed exit, of the jump made at time `s`. -/
def ri (n s : ℕ) : ℤ := cap n (pos s) - 1 - (dep s (pos s) : ℤ)

/-- Number of arrivals at `x` among the first `t` jumps. -/
def arr (t : ℕ) (x : ℤ) : ℕ := ((Finset.range t).filter fun s => pos (s + 1) = x).card

/-- All of the first `t` jumps respect the caps for stage `n`. -/
def Within (n t : ℕ) : Prop := ∀ s, s < t → 0 ≤ ri n s

theorem pos_zero : pos 0 = 0 := rfl

theorem dep_zero (x : ℤ) : dep 0 x = 0 := rfl

theorem dep_succ (t : ℕ) (x : ℤ) :
    dep (t + 1) x = dep t x + if pos t = x then 1 else 0 := by
  unfold dep pos
  show (step (state t)).earlier.count x = _
  unfold step
  simp only [List.count_cons, beq_iff_eq]

theorem pos_succ (t : ℕ) :
    pos (t + 1) = if 0 < pos t then pos t - ((dep t (pos t) : ℤ) + 1)
      else pos t + ((dep t (pos t) : ℤ) + 1) := by
  rfl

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

theorem pos_succ_ri (n s : ℕ) :
    pos (s + 1) = if 0 < pos s then 2 * pos s - n - 1 + ri n s else 2 * pos s + n - ri n s := by
  rw [pos_succ]
  unfold ri cap
  split_ifs <;> ring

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

theorem ri_range (n s : ℕ) (h : 0 ≤ ri n s) : ri n s < cap n (pos (s + 1)) := by
  have e1 := pos_succ_ri n s
  have hk : (0 : ℤ) ≤ (dep s (pos s) : ℤ) := Int.natCast_nonneg _
  have h0 : 0 ≤ ri n s := h
  generalize pos (s + 1) = u at e1 ⊢
  unfold ri at h0 e1 ⊢
  unfold cap at h0 e1 ⊢
  split_ifs at h0 e1 ⊢ <;> omega

end OeisA399658
