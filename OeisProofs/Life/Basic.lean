import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Conway's Game of Life on `Finset (ℤ × ℤ)`: the faithful model

* `nbc s c` is the number of the eight neighbours of `c` that are alive in `s`.
* `step s` is the next generation: a cell is alive iff it has exactly three live neighbours, or it
  is alive and has exactly two (`mem_step`: birth on 3, survival on 2 or 3).
* `run s n` is generation `n`.

Locality: `step_union` (two configurations whose cells are at Chebyshev distance `≥ 3` evolve
independently) and its list form `run_U`.
-/

namespace Life

/-- Cells. -/
abbrev C := ℤ × ℤ

/-- The eight neighbour offsets. -/
def offsL : List C := [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]

/-- Number of live neighbours of `c` in `s`. -/
def nbc (s : Finset C) (c : C) : ℕ :=
  (offsL.map fun d => if c + d ∈ s then 1 else 0).sum

/-- Candidate cells: the cells of `s` and their neighbours. -/
def cand (s : Finset C) : Finset C :=
  s.biUnion fun a => ((0 :: offsL).map fun d => a + d).toFinset

/-- One generation of Life (B3/S23). -/
def step (s : Finset C) : Finset C :=
  (cand s).filter fun c => nbc s c = 3 ∨ (nbc s c = 2 ∧ c ∈ s)

/-- Generation `n` from `s`. -/
def run (s : Finset C) : ℕ → Finset C
  | 0 => s
  | n + 1 => step (run s n)

theorem nbc_eq (s : Finset C) (c : C) : nbc s c =
    (if c + (-1, -1) ∈ s then 1 else 0) + (if c + (-1, 0) ∈ s then 1 else 0) +
    (if c + (-1, 1) ∈ s then 1 else 0) + (if c + (0, -1) ∈ s then 1 else 0) +
    (if c + (0, 1) ∈ s then 1 else 0) + (if c + (1, -1) ∈ s then 1 else 0) +
    (if c + (1, 0) ∈ s then 1 else 0) + (if c + (1, 1) ∈ s then 1 else 0) := by
  simp only [nbc, offsL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem offsL_neg : ∀ d ∈ offsL, -d ∈ offsL := by decide

theorem offsL_small : ∀ d ∈ offsL, |d.1| ≤ 1 ∧ |d.2| ≤ 1 := by decide

theorem nbc_eq_zero {s : Finset C} {c : C} (h : ∀ d ∈ offsL, c + d ∉ s) : nbc s c = 0 := by
  unfold nbc
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  simp [h d hd]

theorem exists_of_nbc_pos {s : Finset C} {c : C} (h : 0 < nbc s c) : ∃ d ∈ offsL, c + d ∈ s := by
  by_contra hc
  push Not at hc
  rw [nbc_eq_zero hc] at h
  exact lt_irrefl _ h

theorem mem_step {s : Finset C} {c : C} : c ∈ step s ↔ nbc s c = 3 ∨ (nbc s c = 2 ∧ c ∈ s) := by
  unfold step
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hpos : 0 < nbc s c := by omega
  obtain ⟨d, hd, hs⟩ := exists_of_nbc_pos hpos
  unfold cand
  rw [Finset.mem_biUnion]
  refine ⟨c + d, hs, ?_⟩
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨-d, List.mem_cons_of_mem _ (offsL_neg d hd), by abel⟩

theorem run_zero (s : Finset C) : run s 0 = s := rfl

theorem run_succ (s : Finset C) (n : ℕ) : run s (n + 1) = step (run s n) := rfl

theorem run_add (s : Finset C) (m n : ℕ) : run s (m + n) = run (run s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, run_succ, ih, run_succ]

/-! ## Translations -/

/-- Translate by `v`. -/
def shift (v : C) (s : Finset C) : Finset C := s.image (· + v)

theorem mem_shift {v c : C} {s : Finset C} : c ∈ shift v s ↔ c - v ∈ s := by
  unfold shift
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨c - v, h, by abel⟩

theorem card_shift (v : C) (s : Finset C) : (shift v s).card = s.card :=
  Finset.card_image_of_injective _ (add_left_injective v)

theorem shift_shift (v w : C) (s : Finset C) : shift v (shift w s) = shift (w + v) s := by
  ext c; simp only [mem_shift]; rw [sub_sub, add_comm v w]

theorem shift_zero (s : Finset C) : shift 0 s = s := by
  ext c; simp [mem_shift]

theorem nbc_shift (v : C) (s : Finset C) (c : C) : nbc (shift v s) c = nbc s (c - v) := by
  unfold nbc
  congr 1
  apply List.map_congr_left
  intro d _hd
  have : c + d - v = c - v + d := by abel
  simp only [mem_shift, this]

theorem step_shift (v : C) (s : Finset C) : step (shift v s) = shift v (step s) := by
  ext c
  rw [mem_shift (s := step s), mem_step, mem_step, nbc_shift, mem_shift]

theorem run_shift (v : C) (s : Finset C) (n : ℕ) : run (shift v s) n = shift v (run s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, ih, step_shift, run_succ]

/-! ## Locality -/

/-- Chebyshev distance at least `3` between all cells of `A` and of `B`. -/
def Far (A B : Finset C) : Prop := ∀ a ∈ A, ∀ b ∈ B, 3 ≤ |a.1 - b.1| ∨ 3 ≤ |a.2 - b.2|

/-- `a` is in the 3×3 block centred at `c`. -/
def Near (a c : C) : Prop := |a.1 - c.1| ≤ 1 ∧ |a.2 - c.2| ≤ 1

theorem near_self (c : C) : Near c c := by simp [Near]

theorem near_add {c d : C} (hd : d ∈ offsL) : Near (c + d) c := by
  obtain ⟨h1, h2⟩ := offsL_small d hd
  simp only [Near, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
  exact ⟨h1, h2⟩

theorem not_far_of_near {a b c : C} (ha : Near a c) (hb : Near b c) :
    ¬ (3 ≤ |a.1 - b.1| ∨ 3 ≤ |a.2 - b.2|) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  rw [abs_le] at h1 h2 h3 h4
  push Not
  constructor <;> rw [abs_lt] <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
    h4.1, h4.2]

theorem Far.disjoint {A B : Finset C} (h : Far A B) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have := h a ha a hb
  simp at this

theorem nbc_union {A B : Finset C} (h : Disjoint A B) (c : C) :
    nbc (A ∪ B) c = nbc A c + nbc B c := by
  unfold nbc
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro d _hd
  by_cases hA : c + d ∈ A
  · have hB : c + d ∉ B := Finset.disjoint_left.mp h hA
    simp [hA, hB]
  · by_cases hB : c + d ∈ B <;> simp [hA, hB]

/-- If no cell of `X` is near `c`, then `c` has no live neighbour in `X` and is dead. -/
theorem away {X : Finset C} {c : C} (h : ∀ x ∈ X, ¬ Near x c) : nbc X c = 0 ∧ c ∉ X :=
  ⟨nbc_eq_zero fun d hd hx => h _ hx (near_add hd), fun hx => h _ hx (near_self c)⟩

theorem step_union_aux {A B : Finset C} (hAB : Disjoint A B) {c : C}
    (hB : ∀ x ∈ B, ¬ Near x c) : c ∈ step (A ∪ B) ↔ c ∈ step A ∨ c ∈ step B := by
  obtain ⟨h0, hc⟩ := away hB
  rw [mem_step, mem_step, mem_step, nbc_union hAB, h0, Finset.mem_union]
  simp [hc]

/-- Locality of Life. -/
theorem step_union {A B : Finset C} (h : Far A B) : step (A ∪ B) = step A ∪ step B := by
  ext c
  rw [Finset.mem_union]
  by_cases hB : ∀ x ∈ B, ¬ Near x c
  · exact step_union_aux h.disjoint hB
  · push Not at hB
    obtain ⟨b, hb, hbc⟩ := hB
    have hA : ∀ x ∈ A, ¬ Near x c := fun a ha hac => not_far_of_near hac hbc (h a ha b hb)
    rw [Finset.union_comm, or_comm]
    exact step_union_aux h.disjoint.symm hA

/-! ## Unions of lists -/

/-- Union of a list of configurations. -/
def U (L : List (Finset C)) : Finset C := L.foldr (· ∪ ·) ∅

theorem step_empty : step ∅ = ∅ := by
  ext c; simp [step, cand]

theorem far_U {A : Finset C} {L : List (Finset C)} (h : ∀ B ∈ L, Far A B) : Far A (U L) := by
  intro a ha b hb
  induction L with
  | nil => simp [U] at hb
  | cons B L ih =>
    simp only [U, List.foldr_cons, Finset.mem_union] at hb
    rcases hb with hb | hb
    · exact h B (by simp) a ha b hb
    · exact ih (fun B' hB' => h B' (by simp [hB'])) hb

theorem step_U {L : List (Finset C)} (h : L.Pairwise Far) : step (U L) = U (L.map step) := by
  induction L with
  | nil => simp [U, step_empty]
  | cons A L ih =>
    rw [List.pairwise_cons] at h
    show step (A ∪ U L) = step A ∪ U (L.map step)
    rw [step_union (far_U h.1), ih h.2]

/-- If the pieces stay pairwise far apart forever, the union evolves piecewise. -/
theorem run_U {L : List (Finset C)} (h : ∀ t, (L.map fun P => run P t).Pairwise Far) :
    ∀ t, run (U L) t = U (L.map fun P => run P t) := by
  intro t
  induction t with
  | zero => simp [run_zero]
  | succ t ih =>
    rw [run_succ, ih, step_U (h t), List.map_map]
    rfl

theorem disjoint_U {A : Finset C} {L : List (Finset C)} (h : ∀ B ∈ L, Disjoint A B) :
    Disjoint A (U L) := by
  induction L with
  | nil => simp [U]
  | cons B L ih =>
    show Disjoint A (B ∪ U L)
    rw [Finset.disjoint_union_right]
    exact ⟨h B (by simp), ih (fun B' hB' => h B' (by simp [hB']))⟩

theorem card_U {L : List (Finset C)} (h : L.Pairwise Disjoint) :
    (U L).card = (L.map Finset.card).sum := by
  induction L with
  | nil => simp [U]
  | cons A L ih =>
    rw [List.pairwise_cons] at h
    show (A ∪ U L).card = _
    rw [Finset.card_union_of_disjoint (disjoint_U h.1), ih h.2]
    simp

theorem U_toFinset (L : List (List C)) : U (L.map List.toFinset) = L.flatten.toFinset := by
  induction L with
  | nil => simp [U]
  | cons l L ih =>
    simp only [U, List.map_cons, List.foldr_cons, List.flatten_cons, List.toFinset_append] at *
    rw [ih]

end Life
