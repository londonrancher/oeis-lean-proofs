import OeisProofs.Life.Decomp
import OeisProofs.Life.Period
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Decompositions into translating periodic pieces, with a common period `P`

A piece (`PG`) is given by the explicit list of its phases `ph = [L₀, …, L_{P-1}]` (lists of cells),
a velocity `v` (translation per `P` generations) and a box `b` bounding all phases in the four
directions `x`, `y`, `x + y`, `x - y`.

`PGok P p`:
* `step Lⱼ = Lⱼ₊₁` for `j + 1 < P` and `step L_{P-1} = shift v L₀`;
* every cell of every phase lies in `b`.

`sep8 p q` (decidable): along one of the four directions the boxes have a gap (`3` for `x`, `y`,
`6` for `x ± y`) and the relative velocity does not close it. Then the two pieces stay at Chebyshev
distance `≥ 3` forever (`sep8_far`).

* `decompG_run`: the union evolves piecewise forever; `decompG_card`: its population at time `t`
  is the sum of the phase populations at `t % P`.
* `not_stab_of_moving`: if one piece moves (`v ≠ 0`) and is nonempty, the union is never eventually
  periodic.
-/

namespace Life

/-- Bounds in the directions `x`, `y`, `x + y`, `x - y`. -/
structure Box8 where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ
  u0 : ℤ
  u1 : ℤ
  w0 : ℤ
  w1 : ℤ
deriving DecidableEq

def inB8 (b : Box8) (c : C) : Prop :=
  b.x0 ≤ c.1 ∧ c.1 ≤ b.x1 ∧ b.y0 ≤ c.2 ∧ c.2 ≤ b.y1 ∧ b.u0 ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ b.u1 ∧
    b.w0 ≤ c.1 - c.2 ∧ c.1 - c.2 ≤ b.w1

instance (b : Box8) (c : C) : Decidable (inB8 b c) := by unfold inB8; infer_instance

/-- Piece data: phases, velocity, box. -/
structure PG where
  ph : List (List C)
  v : C
  b : Box8

/-- Phase `j` as a configuration. -/
def PG.G (p : PG) (j : ℕ) : Finset C := (p.ph.getD j []).toFinset

/-- The piece at time `0`. -/
def PG.F (p : PG) : Finset C := p.G 0

/-- All cells of all phases are in the box (a Boolean check). -/
def PG.boundsOK (p : PG) : Bool := p.ph.all fun L => L.all fun c => decide (inB8 p.b c)

structure PGok (P : ℕ) (p : PG) : Prop where
  len : p.ph.length = P
  pos : 0 < P
  next : ∀ j, j + 1 < P → step (p.G j) = p.G (j + 1)
  last : step (p.G (P - 1)) = shift p.v (p.G 0)
  bounds : p.boundsOK = true

theorem PGok.run_lt {P : ℕ} {p : PG} (h : PGok P p) : ∀ j, j < P → run p.F j = p.G j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih => intro hj; rw [run_succ, ih (by omega), h.next j hj]

theorem PGok.run_P {P : ℕ} {p : PG} (h : PGok P p) : run p.F P = shift p.v p.F := by
  obtain ⟨k, hk⟩ : ∃ k, P = k + 1 := ⟨P - 1, by have := h.pos; omega⟩
  rw [hk, run_succ, h.run_lt k (by omega), show k = P - 1 by omega, h.last]
  rfl

theorem run_periodP {P : ℕ} {F : Finset C} {v : C} (h : run F P = shift v F) (k j : ℕ) :
    run F (P * k + j) = shift (mulv k v) (run F j) := by
  induction k with
  | zero => simp [mulv_zero, shift_zero]
  | succ k ih =>
    rw [show P * (k + 1) + j = P + (P * k + j) by ring, run_add, h, run_shift, ih, shift_shift,
      mulv_succ, add_comm]

theorem PGok.run_eq {P : ℕ} {p : PG} (h : PGok P p) (t : ℕ) :
    run p.F t = shift (mulv (t / P) p.v) (p.G (t % P)) := by
  conv_lhs => rw [← Nat.div_add_mod t P]
  rw [run_periodP h.run_P, h.run_lt _ (Nat.mod_lt _ h.pos)]

theorem PGok.mem_G {P : ℕ} {p : PG} (h : PGok P p) {j : ℕ} {c : C} (hc : c ∈ p.G j) :
    inB8 p.b c := by
  have hb := h.bounds
  unfold PG.boundsOK at hb
  rw [List.all_eq_true] at hb
  unfold PG.G at hc
  rw [List.mem_toFinset] at hc
  have hj : j < p.ph.length := by
    by_contra hj
    rw [List.getD_eq_default _ _ (by omega)] at hc
    simp at hc
  have := hb _ (List.getElem_mem hj)
  rw [List.getD_eq_getElem _ _ hj] at hc
  have := (List.all_eq_true.mp this) c hc
  simpa using this

theorem PGok.box {P : ℕ} {p : PG} (h : PGok P p) (t : ℕ) :
    ∀ c ∈ run p.F t, inB8 p.b (c - mulv (t / P) p.v) := by
  intro c hc
  rw [h.run_eq, mem_shift] at hc
  exact h.mem_G hc

theorem PGok.card {P : ℕ} {p : PG} (h : PGok P p) (t : ℕ) :
    (run p.F t).card = (p.G (t % P)).card := by
  rw [h.run_eq, card_shift]

/-- Separation check. -/
def sep8 (p q : PG) : Bool :=
  decide ((p.b.x1 + 3 ≤ q.b.x0 ∧ p.v.1 ≤ q.v.1) ∨ (q.b.x1 + 3 ≤ p.b.x0 ∧ q.v.1 ≤ p.v.1) ∨
    (p.b.y1 + 3 ≤ q.b.y0 ∧ p.v.2 ≤ q.v.2) ∨ (q.b.y1 + 3 ≤ p.b.y0 ∧ q.v.2 ≤ p.v.2) ∨
    (p.b.u1 + 6 ≤ q.b.u0 ∧ p.v.1 + p.v.2 ≤ q.v.1 + q.v.2) ∨
    (q.b.u1 + 6 ≤ p.b.u0 ∧ q.v.1 + q.v.2 ≤ p.v.1 + p.v.2) ∨
    (p.b.w1 + 6 ≤ q.b.w0 ∧ p.v.1 - p.v.2 ≤ q.v.1 - q.v.2) ∨
    (q.b.w1 + 6 ≤ p.b.w0 ∧ q.v.1 - q.v.2 ≤ p.v.1 - p.v.2))

theorem far_of_diff {a b : C} (h : 3 ≤ |a.1 - b.1| ∨ 3 ≤ |a.2 - b.2| ∨ 6 ≤ |(a.1 + a.2) - (b.1 + b.2)| ∨
    6 ≤ |(a.1 - a.2) - (b.1 - b.2)|) : 3 ≤ |a.1 - b.1| ∨ 3 ≤ |a.2 - b.2| := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rw [abs_lt] at h1 h2
  rcases h with h | h | h | h
  · linarith [abs_lt.mpr h1]
  · linarith [abs_lt.mpr h2]
  · rcases abs_cases ((a.1 + a.2) - (b.1 + b.2)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h <;>
      linarith [h1.1, h1.2, h2.1, h2.2]
  · rcases abs_cases ((a.1 - a.2) - (b.1 - b.2)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h <;>
      linarith [h1.1, h1.2, h2.1, h2.2]

theorem sep8_far {p q : PG} (h : sep8 p q = true) (k : ℕ) {a b : C}
    (ha : inB8 p.b (a - mulv k p.v)) (hb : inB8 q.b (b - mulv k q.v)) :
    3 ≤ |a.1 - b.1| ∨ 3 ≤ |a.2 - b.2| := by
  apply far_of_diff
  unfold sep8 at h
  rw [decide_eq_true_eq] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hb
  simp only [mulv, Prod.fst_sub, Prod.snd_sub] at a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8
  have hk : (0 : ℤ) ≤ k := by positivity
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := mul_le_mul_of_nonneg_left h2 hk
    left; rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · have := mul_le_mul_of_nonneg_left h2 hk
    left; exact le_trans (by linarith) (le_abs_self _)
  · have := mul_le_mul_of_nonneg_left h2 hk
    right; left; rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · have := mul_le_mul_of_nonneg_left h2 hk
    right; left; exact le_trans (by linarith) (le_abs_self _)
  · have := mul_le_mul_of_nonneg_left h2 hk
    right; right; left; rw [abs_sub_comm]; exact le_trans (by nlinarith) (le_abs_self _)
  · have := mul_le_mul_of_nonneg_left h2 hk
    right; right; left; exact le_trans (by nlinarith) (le_abs_self _)
  · have := mul_le_mul_of_nonneg_left h2 hk
    right; right; right; rw [abs_sub_comm]; exact le_trans (by nlinarith) (le_abs_self _)
  · have := mul_le_mul_of_nonneg_left h2 hk
    right; right; right; exact le_trans (by nlinarith) (le_abs_self _)

theorem decompG_far {P : ℕ} {ps : List PG} (hok : ∀ p ∈ ps, PGok P p)
    (hsep : ps.Pairwise fun p q => sep8 p q = true) (t : ℕ) :
    ((ps.map PG.F).map fun F => run F t).Pairwise Far := by
  rw [List.map_map, List.pairwise_map]
  refine hsep.imp_of_mem ?_
  intro p q hp hq hpq a ha b hb
  exact sep8_far hpq (t / P) ((hok p hp).box t a ha) ((hok q hq).box t b hb)

theorem decompG_run {P : ℕ} {ps : List PG} (hok : ∀ p ∈ ps, PGok P p)
    (hsep : ps.Pairwise fun p q => sep8 p q = true) (t : ℕ) :
    run (U (ps.map PG.F)) t = U ((ps.map PG.F).map fun F => run F t) :=
  run_U (decompG_far hok hsep) t

theorem decompG_card {P : ℕ} {ps : List PG} (hok : ∀ p ∈ ps, PGok P p)
    (hsep : ps.Pairwise fun p q => sep8 p q = true) (t : ℕ) :
    (run (U (ps.map PG.F)) t).card = (ps.map fun p => (p.G (t % P)).card).sum := by
  rw [decompG_run hok hsep, card_U ((decompG_far hok hsep t).imp Far.disjoint), List.map_map,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact (hok p hp).card t

theorem subset_U {A : Finset C} {L : List (Finset C)} (h : A ∈ L) : A ⊆ U L := by
  induction L with
  | nil => simp at h
  | cons B L ih =>
    intro c hc
    simp only [U, List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl hc
    · exact Or.inr (ih h hc)

/-- A bounded set of cells. -/
theorem exists_bound (S : Finset C) : ∃ B : ℤ, ∀ c ∈ S, |c.1| ≤ B ∧ |c.2| ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S _ ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (|a.1| + |a.2|), fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · constructor <;> apply le_max_of_le_right <;> linarith [abs_nonneg c.1, abs_nonneg c.2]
    · exact ⟨le_max_of_le_left (hB c hc).1, le_max_of_le_left (hB c hc).2⟩

/-- An eventually periodic evolution stays in a bounded region. -/
theorem Stab.bounded {s : Finset C} {T q : ℕ} (h : Stab s T q) :
    ∃ B : ℤ, ∀ n, T ≤ n → ∀ c ∈ run s n, |c.1| ≤ B ∧ |c.2| ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound ((Finset.range q).biUnion fun j => run s (T + j))
  refine ⟨B, fun n hn c hc => hB c ?_⟩
  rw [h.run_mod n hn] at hc
  rw [Finset.mem_biUnion]
  exact ⟨(n - T) % q, Finset.mem_range.mpr (Nat.mod_lt _ h.1), hc⟩

/-- If some piece moves, the union is never eventually periodic. -/
theorem not_stab_of_moving {P : ℕ} {ps : List PG} (hok : ∀ p ∈ ps, PGok P p)
    (hsep : ps.Pairwise fun p q => sep8 p q = true) {p : PG} (hp : p ∈ ps) (hv : p.v ≠ 0)
    (hne : p.F.Nonempty) : ∀ T q, ¬ Stab (U (ps.map PG.F)) T q := by
  intro T q hS
  obtain ⟨B, hB⟩ := hS.bounded
  obtain ⟨c, hc⟩ := hne
  -- at time `P * k`, the cell `c + k • v` is alive
  have key : ∀ k, T ≤ P * k → |c.1 + k * p.v.1| ≤ B ∧ |c.2 + k * p.v.2| ≤ B := by
    intro k hk
    have hmem : c + mulv k p.v ∈ run (U (ps.map PG.F)) (P * k) := by
      rw [decompG_run hok hsep]
      apply subset_U (A := run p.F (P * k))
      · exact List.mem_map.mpr ⟨p.F, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
      · have := run_periodP (hok p hp).run_P k 0
        rw [Nat.add_zero, run_zero] at this
        rw [this, mem_shift]; simpa using hc
    have := hB _ hk _ hmem
    simpa [mulv, mul_comm] using this
  have hP := (hok p hp).pos
  have hv' : p.v.1 ≠ 0 ∨ p.v.2 ≠ 0 := by
    by_contra h; push Not at h; exact hv (Prod.ext h.1 h.2)
  -- choose `k` large
  set k : ℕ := T + (B + |c.1| + |c.2| + 1).toNat with hk
  have hTk : T ≤ P * k := le_trans (by omega) (Nat.le_mul_of_pos_left k hP)
  obtain ⟨k1, k2⟩ := key k hTk
  have hkB : (B + |c.1| + |c.2| + 1 : ℤ) ≤ k := by
    rw [hk]; push_cast; have := Int.self_le_toNat (B + |c.1| + |c.2| + 1); omega
  rcases hv' with h | h
  · have : (k : ℤ) ≤ |k * p.v.1| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ k)]
      have : 1 ≤ |p.v.1| := Int.one_le_abs h
      nlinarith
    have := abs_sub_abs_le_abs_sub (k * p.v.1) (-c.1)
    rw [abs_neg, sub_neg_eq_add, add_comm] at this
    linarith [abs_nonneg c.2]
  · have : (k : ℤ) ≤ |k * p.v.2| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ k)]
      have : 1 ≤ |p.v.2| := Int.one_le_abs h
      nlinarith
    have := abs_sub_abs_le_abs_sub (k * p.v.2) (-c.2)
    rw [abs_neg, sub_neg_eq_add, add_comm] at this
    linarith [abs_nonneg c.1]

/-- Not eventually periodic ⇒ all generations distinct ⇒ infinitely many configurations. -/
theorem run_injective_of {s : Finset C} (h : ∀ T q, ¬ Stab s T q) : Function.Injective (run s) := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h a (b - a) (stab_of_eq (by omega) (by rw [show a + (b - a) = b by omega]; exact hab.symm))
  · exact h b (a - b) (stab_of_eq (by omega) (by rw [show b + (a - b) = a by omega]; exact hab))

theorem range_infinite_of {s : Finset C} (h : ∀ T q, ¬ Stab s T q) : (Set.range (run s)).Infinite :=
  Set.infinite_range_of_injective (run_injective_of h)

/-- For an eventually periodic evolution with exact pre-period `T` and exact period `p`, there are
exactly `T + p` distinct configurations. -/
theorem range_ncard {s : Finset C} {T p : ℕ} (hp : 0 < p) (h : run s (T + p) = run s T)
    (hq : ∀ q, 0 < q → q < p → run s (T + q) ≠ run s T)
    (hpre : T = 0 ∨ run s (T - 1 + p) ≠ run s (T - 1)) : (Set.range (run s)).ncard = T + p := by
  have hS := stab_of_eq hp h
  have e : Set.range (run s) = (Finset.range (T + p)).image (run s) := by
    ext X
    simp only [Set.mem_range, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨n, rfl⟩
      by_cases hn : n < T + p
      · exact ⟨n, hn, rfl⟩
      · refine ⟨T + (n - T) % p, by have := Nat.mod_lt (n - T) hp; omega, ?_⟩
        rw [← hS.run_mod n (by omega)]
    · rintro ⟨n, -, rfl⟩; exact ⟨n, rfl⟩
  rw [e, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  have lt := stab_least_time hp h hpre
  have lp := stab_least_period h hq
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hS' := stab_of_eq (s := s) (T := a) (p := b - a) (by omega)
      (by rw [show a + (b - a) = b by omega]; exact hab.symm)
    have := lt a _ hS'; have := lp a _ hS'; omega
  · have hS' := stab_of_eq (s := s) (T := b) (p := a - b) (by omega)
      (by rw [show b + (a - b) = a by omega]; exact hab)
    have := lt b _ hS'; have := lp b _ hS'; omega

end Life
