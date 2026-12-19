import Mathlib.Tactic

/-!
# OEIS A329981: arithmetic of the segment invariant

Segment `s ≥ 3` (with `m = s / 3`, `t = s % 3`) starts at a zero.  These are pure
arithmetic facts about the closed forms of the visit counts.
-/

namespace OeisA329981

/-- Closed form of the visit counts at the start of segment `s` (`s ≥ 3`). -/
def C (s v : ℕ) : ℕ :=
  if v = 0 then s - 1
  else if v < s / 3 then 3 * ((s - 1 - v) / 2)
  else if 2 * v + 3 ≤ s then 3 * (s - 2 - 2 * v) - 1
  else if 2 * v + 2 = s then 1
  else 0

/-- `1` for the segments of type `P` (`s % 3 = 2`), which begin with a degenerate block. -/
def j0 (s : ℕ) : ℕ := if s % 3 = 2 then 1 else 0

/-- Index of the last value (`s / 3 + J s`) of segment `s`. -/
def J (s : ℕ) : ℕ := (s / 3 + s % 3 - 1) / 2

/-- Length of segment `s`. -/
def L (s : ℕ) : ℕ := 2 + 6 * J s - 2 * j0 s

/-- Visit counts when block `j` of segment `s` begins. -/
def E (s j v : ℕ) : ℕ :=
  C s v + (if v = 0 then 1 else 0) + (if s % 3 = 2 ∧ v = s / 3 then 4 else 0)
    + (if s / 3 + j0 s ≤ v ∧ v < s / 3 + j then 3 else 0)
    + (if 1 ≤ v ∧ v + 2 * (s / 3) + 2 ≤ s ∧ (s - 2 - 2 * (s / 3) - v) % 2 = 0 ∧
          2 * j0 s ≤ s - 2 - 2 * (s / 3) - v ∧ s - 2 - 2 * (s / 3) - v < 2 * j then 3 else 0)

theorem j0_le_J (s : ℕ) (hs : 3 ≤ s) : j0 s ≤ J s := by
  unfold j0 J; split_ifs <;> omega

theorem C_zero (s : ℕ) (hs : 3 ≤ s) : (C s 0 + 1) / 3 = s / 3 := by
  unfold C; simp only [ite_true]; omega

theorem E_init (s v : ℕ) (h : j0 s = 0) :
    E s 0 v = C s v + (if 0 = v then 1 else 0) := by
  unfold E j0 at *
  split_ifs at * <;> omega

theorem E_init_P (s v : ℕ) (h : s % 3 = 2) :
    E s 1 v = C s v + (if 0 = v then 1 else 0) + (if s / 3 = v then 4 else 0) := by
  unfold E j0 at *
  split_ifs at * <;> omega

theorem C_P (s : ℕ) (hs : 3 ≤ s) (h : s % 3 = 2) : C s (s / 3) = 3 * (s / 3) - 1 := by
  unfold C; split_ifs <;> omega

/-- Replace `s / 3`, `s % 3` by fresh variables `m`, `t` and split on `t`. -/
macro "split3 " s:ident : tactic => `(tactic| (
  have hs3 := Nat.div_add_mod $s 3
  have ht3 : $s % 3 < 3 := Nat.mod_lt $s (by norm_num)
  generalize $s / 3 = m at *
  generalize $s % 3 = t at *
  subst hs3
  interval_cases t))

/-- Close an arithmetic goal after case splits, cleaning up `False ∧ _` hypotheses. -/
macro "fin_arith" : tactic => `(tactic| first
  | omega
  | (simp only [false_and, and_false, IsEmpty.forall_iff, not_true_eq_false] at *)
  | (simp only [false_and, and_false, not_true_eq_false] at *; omega))

theorem B_pos (s j : ℕ) (hs : 3 ≤ s) (hj0 : j0 s ≤ j) (hj : j < J s) :
    1 ≤ s - 2 - 2 * (s / 3) - 2 * j ∧ s - 2 - 2 * (s / 3) - 2 * j < s / 3 := by
  unfold J j0 at *; split_ifs at * <;> fin_arith

set_option maxHeartbeats 4000000 in
theorem E_A (s j : ℕ) (hs : 3 ≤ s) (hj0 : j0 s ≤ j) (hj : j < J s) :
    E s j (s / 3 + j) + 1 = 3 * (s - 2 - 2 * (s / 3) - 2 * j) := by
  unfold E C j0 J at *
  split3 s <;> split_ifs at * <;> fin_arith

set_option maxHeartbeats 4000000 in
theorem E_B (s j : ℕ) (hs : 3 ≤ s) (hj0 : j0 s ≤ j) (hj : j < J s) :
    E s j (s - 2 - 2 * (s / 3) - 2 * j) = 3 * (s / 3 + j) := by
  unfold E C j0 J at *
  split3 s <;> split_ifs at * <;> fin_arith

set_option maxHeartbeats 4000000 in
theorem E_succ (s j v : ℕ) (hs : 3 ≤ s) (hj0 : j0 s ≤ j) (hj : j < J s) :
    E s (j + 1) v = E s j v + (if s / 3 + j = v then 3 else 0) +
      (if s - 2 - 2 * (s / 3) - 2 * j = v then 3 else 0) := by
  unfold E j0 J at *
  generalize C s v = c
  split3 s <;> split_ifs at * <;> fin_arith

set_option maxHeartbeats 4000000 in
theorem E_end (s : ℕ) (hs : 3 ≤ s) : E s (J s) (s / 3 + J s) ≤ 1 := by
  unfold E C j0 J at *
  split3 s <;> split_ifs at * <;> fin_arith

set_option maxHeartbeats 40000000 in
theorem C_next (s v : ℕ) (hs : 3 ≤ s) :
    C (s + 1) v = E s (J s) v + (if s / 3 + J s = v then 1 else 0) := by
  have h' : (s + 1) / 3 = s / 3 + (s % 3 + 1) / 3 := by omega
  unfold E C j0 J at *
  rw [h']
  split3 s <;> split_ifs at * <;> fin_arith

end OeisA329981
