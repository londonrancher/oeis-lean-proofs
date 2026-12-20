import OeisProofs.Life.Basic

/-!
# Configurations that split into non-interacting periodic pieces

A piece (`PD`) is a finite list of cells together with a velocity `v` and a box. `pdOK p` is a
decidable check (done by the kernel) that

* after 4 generations the piece is itself translated by `v` (`v = 0` for still lifes and period-2
  oscillators; `v = (±1, ±1)` for gliders);
* in each of the generations `0, 1, 2, 3` the piece has `p.card` cells, all inside `p.box`.

`sepOK p q` is a decidable sufficient condition for the two pieces to stay at Chebyshev distance
`≥ 3` forever: along one axis the boxes are separated by a gap of at least `3` and the relative
velocity along that axis does not close the gap.

`decomp_card`: if all pieces pass `pdOK` and all pairs pass `sepOK`, then for every `t` the
population of the union at generation `t` is the sum of the `card` fields.
-/

namespace Life

/-- `k • v`. -/
def mulv (k : ℕ) (v : C) : C := ((k : ℤ) * v.1, (k : ℤ) * v.2)

theorem mulv_succ (k : ℕ) (v : C) : mulv (k + 1) v = mulv k v + v := by
  simp only [mulv]; push_cast; ext <;> simp <;> ring

theorem mulv_zero (v : C) : mulv 0 v = 0 := by simp [mulv]

/-- Translational periodicity with period 4. -/
theorem run_period {P : Finset C} {v : C} (h : run P 4 = shift v P) (k j : ℕ) :
    run P (4 * k + j) = shift (mulv k v) (run P j) := by
  induction k with
  | zero => simp [mulv_zero, shift_zero]
  | succ k ih =>
    rw [show 4 * (k + 1) + j = 4 + (4 * k + j) by ring, run_add, h, run_shift, ih, shift_shift,
      mulv_succ, add_comm]

/-- A box `[x0, x1] × [y0, y1]`. -/
structure Bx where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ
deriving DecidableEq

def inBox (b : Bx) (c : C) : Prop := b.x0 ≤ c.1 ∧ c.1 ≤ b.x1 ∧ b.y0 ≤ c.2 ∧ c.2 ≤ b.y1

instance (b : Bx) (c : C) : Decidable (inBox b c) := by unfold inBox; infer_instance

/-- Piece data. -/
structure PD where
  cells : List C
  v : C
  box : Bx
  card : ℕ

def PD.F (p : PD) : Finset C := p.cells.toFinset

/-- The kernel check on one piece. -/
def pdOK (p : PD) : Bool :=
  decide (run p.F 4 = shift p.v p.F) &&
    (List.range 4).all fun j => decide ((run p.F j).card = p.card ∧ ∀ c ∈ run p.F j, inBox p.box c)

/-- The kernel check on a pair of pieces. -/
def sepOK (p q : PD) : Bool :=
  decide ((p.box.x1 + 3 ≤ q.box.x0 ∧ p.v.1 ≤ q.v.1) ∨ (q.box.x1 + 3 ≤ p.box.x0 ∧ q.v.1 ≤ p.v.1) ∨
    (p.box.y1 + 3 ≤ q.box.y0 ∧ p.v.2 ≤ q.v.2) ∨ (q.box.y1 + 3 ≤ p.box.y0 ∧ q.v.2 ≤ p.v.2))

theorem pd_run {p : PD} (h : pdOK p = true) (t : ℕ) :
    run p.F t = shift (mulv (t / 4) p.v) (run p.F (t % 4)) := by
  unfold pdOK at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  conv_lhs => rw [← Nat.div_add_mod t 4]
  exact run_period h.1 _ _

theorem pd_small {p : PD} (h : pdOK p = true) {j : ℕ} (hj : j < 4) :
    (run p.F j).card = p.card ∧ ∀ c ∈ run p.F j, inBox p.box c := by
  unfold pdOK at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 j (List.mem_range.mpr hj)
  rwa [decide_eq_true_eq] at this

theorem pd_card {p : PD} (h : pdOK p = true) (t : ℕ) : (run p.F t).card = p.card := by
  rw [pd_run h, card_shift]
  exact (pd_small h (Nat.mod_lt _ (by norm_num))).1

theorem pd_box {p : PD} (h : pdOK p = true) (t : ℕ) :
    ∀ c ∈ run p.F t, inBox p.box (c - mulv (t / 4) p.v) := by
  intro c hc
  rw [pd_run h, mem_shift] at hc
  exact (pd_small h (Nat.mod_lt _ (by norm_num))).2 _ hc

theorem sep_far {p q : PD} (h : sepOK p q = true) (k : ℕ) {a b : C}
    (ha : inBox p.box (a - mulv k p.v)) (hb : inBox q.box (b - mulv k q.v)) :
    3 ≤ |a.1 - b.1| ∨ 3 ≤ |a.2 - b.2| := by
  unfold sepOK at h
  rw [decide_eq_true_eq] at h
  obtain ⟨ha1, ha2, ha3, ha4⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
  simp only [mulv, Prod.fst_sub, Prod.snd_sub] at ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4
  have hk : (0 : ℤ) ≤ k := by positivity
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := mul_le_mul_of_nonneg_left h2 hk
    left; rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · have := mul_le_mul_of_nonneg_left h2 hk
    left; exact le_trans (by linarith) (le_abs_self _)
  · have := mul_le_mul_of_nonneg_left h2 hk
    right; rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · have := mul_le_mul_of_nonneg_left h2 hk
    right; exact le_trans (by linarith) (le_abs_self _)

/-- The pieces stay pairwise far apart at every generation. -/
theorem decomp_far {ps : List PD} (hok : ∀ p ∈ ps, pdOK p = true)
    (hsep : ps.Pairwise fun p q => sepOK p q = true) (t : ℕ) :
    ((ps.map PD.F).map fun P => run P t).Pairwise Far := by
  rw [List.map_map, List.pairwise_map]
  refine hsep.imp_of_mem ?_
  intro p q hp hq hpq a ha b hb
  exact sep_far hpq (t / 4) (pd_box (hok p hp) t a ha) (pd_box (hok q hq) t b hb)

/-- The union evolves piecewise, and its population is the sum of the pieces' populations. -/
theorem decomp_run {ps : List PD} (hok : ∀ p ∈ ps, pdOK p = true)
    (hsep : ps.Pairwise fun p q => sepOK p q = true) (t : ℕ) :
    run (U (ps.map PD.F)) t = U ((ps.map PD.F).map fun P => run P t) :=
  run_U (decomp_far hok hsep) t

theorem decomp_card {ps : List PD} (hok : ∀ p ∈ ps, pdOK p = true)
    (hsep : ps.Pairwise fun p q => sepOK p q = true) (t : ℕ) :
    (run (U (ps.map PD.F)) t).card = (ps.map PD.card).sum := by
  rw [decomp_run hok hsep, card_U ((decomp_far hok hsep t).imp Far.disjoint), List.map_map,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact pd_card (hok p hp) t

end Life
