import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Basic

/-!
# Langton's ant on a periodic tiling: the faithful model and the generic highway lemma

A tile is a pair `(c, t)` of a lattice cell `c : ℤ × ℤ` and a tile-type index `t : ℕ` (each
lattice cell of the periodic tiling contains finitely many tiles, one of each type).

A state is a finite set `blk` of black tiles, the ant's cell `p`, the type `t` of the tile it
stands on and an extra "heading" datum `d : ℕ` (a direction index, or the type of the tile it
came from, depending on the encoding of the tiling).

The tiling and the turning rule are given together by a transition table
`tr : ℕ → ℕ → Bool → (ℤ × ℤ) × ℕ × ℕ`: standing on a tile of type `t` with heading `d`, whose
colour is `b` (`true` = black), the ant flips the tile and moves to the tile of type `t'` in the
cell `p + off` with new heading `d'`, where `tr t d b = (off, t', d')`.

Translations of the lattice act on states; the step commutes with them (`step_shift`). The
generic highway lemma `highway` is the tiling version of `Langton.highway`.
-/

namespace Tiling

/-- A tile: lattice cell and tile type. -/
abbrev Tile := (ℤ × ℤ) × ℕ

/-- A transition table (tiling + turning rule). -/
abbrev Table := ℕ → ℕ → Bool → (ℤ × ℤ) × ℕ × ℕ

/-- A state of one ant. -/
structure Ant where
  blk : Finset Tile
  p : ℤ × ℤ
  t : ℕ
  d : ℕ
deriving DecidableEq

/-- One move of the ant. -/
def step (tr : Table) (s : Ant) : Ant :=
  if (s.p, s.t) ∈ s.blk then
    ⟨s.blk.erase (s.p, s.t), s.p + (tr s.t s.d true).1, (tr s.t s.d true).2.1,
      (tr s.t s.d true).2.2⟩
  else
    ⟨insert (s.p, s.t) s.blk, s.p + (tr s.t s.d false).1, (tr s.t s.d false).2.1,
      (tr s.t s.d false).2.2⟩

/-- `n` moves. -/
def run (tr : Table) (s : Ant) : ℕ → Ant
  | 0 => s
  | n + 1 => step tr (run tr s n)

theorem run_zero (tr : Table) (s : Ant) : run tr s 0 = s := rfl
theorem run_succ (tr : Table) (s : Ant) (n : ℕ) : run tr s (n + 1) = step tr (run tr s n) := rfl

theorem run_add (tr : Table) (s : Ant) (m n : ℕ) : run tr s (m + n) = run tr (run tr s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, run_succ, run_succ, ih]

theorem run_succ' (tr : Table) (s : Ant) (n : ℕ) : run tr s (n + 1) = run tr (step tr s) n := by
  rw [Nat.add_comm, run_add]; rfl

/-! ## Translation -/

/-- Translation of tiles by a lattice vector. -/
def tshift (v : ℤ × ℤ) : Tile ↪ Tile :=
  ⟨fun x => (x.1 + v, x.2), fun x y h => by
    simp only [Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2⟩

theorem tshift_apply (v : ℤ × ℤ) (x : Tile) : tshift v x = (x.1 + v, x.2) := rfl

/-- Translate a whole state by `v`. -/
def shift (v : ℤ × ℤ) (s : Ant) : Ant :=
  ⟨s.blk.map (tshift v), s.p + v, s.t, s.d⟩

theorem mem_shift_blk {v : ℤ × ℤ} {x : Tile} {s : Ant} :
    x ∈ (shift v s).blk ↔ (x.1 - v, x.2) ∈ s.blk := by
  simp only [shift, Finset.mem_map, tshift_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨(x.1 - v, x.2), h, by simp⟩

theorem step_shift (tr : Table) (v : ℤ × ℤ) (s : Ant) :
    step tr (shift v s) = shift v (step tr s) := by
  have hm : (s.p + v, s.t) ∈ s.blk.map (tshift v) ↔ (s.p, s.t) ∈ s.blk := by
    rw [show ((s.p + v, s.t) : Tile) = tshift v (s.p, s.t) from rfl, Finset.mem_map' (tshift v)]
  unfold step shift
  simp only [hm]
  split_ifs with h
  · simp only [Ant.mk.injEq, and_true]
    refine ⟨?_, by abel⟩
    rw [show ((s.p + v, s.t) : Tile) = tshift v (s.p, s.t) from rfl, Finset.map_erase]
  · simp only [Ant.mk.injEq, and_true]
    refine ⟨?_, by abel⟩
    rw [show ((s.p + v, s.t) : Tile) = tshift v (s.p, s.t) from rfl, Finset.map_insert]

theorem run_shift (tr : Table) (v : ℤ × ℤ) (s : Ant) (n : ℕ) :
    run tr (shift v s) n = shift v (run tr s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, run_succ, ih, step_shift]

theorem card_shift (v : ℤ × ℤ) (s : Ant) : (shift v s).blk.card = s.blk.card := by
  simp [shift]

/-! ## Agreement on a region of cells -/

/-- `b₁` and `b₂` have the same tiles in the cells of the region `R`. -/
def Agree (R : ℤ × ℤ → Prop) (b₁ b₂ : Finset Tile) : Prop :=
  ∀ x : Tile, R x.1 → (x ∈ b₁ ↔ x ∈ b₂)

/-- Same cell, tile type and heading, same colours on `R`. -/
def Equiv (R : ℤ × ℤ → Prop) (s u : Ant) : Prop :=
  s.p = u.p ∧ s.t = u.t ∧ s.d = u.d ∧ Agree R s.blk u.blk

/-- A finite check for agreement. -/
theorem agree_of_filter {R : ℤ × ℤ → Prop} [DecidablePred R] {b₁ b₂ : Finset Tile}
    (h : b₁.filter (fun x => R x.1) = b₂.filter (fun x => R x.1)) : Agree R b₁ b₂ := by
  intro x hx
  have := congrArg (x ∈ ·) h
  simpa [Finset.mem_filter, hx] using this

/-- The change of the number of black tiles in one move. -/
theorem card_step (tr : Table) (s : Ant) :
    ((step tr s).blk.card : ℤ) = s.blk.card + if (s.p, s.t) ∈ s.blk then -1 else 1 := by
  unfold step
  split_ifs with h
  · rw [Finset.card_erase_of_mem h]
    have : 0 < s.blk.card := Finset.card_pos.mpr ⟨_, h⟩
    push_cast [Nat.cast_sub (by omega : 1 ≤ s.blk.card)]; ring
  · rw [Finset.card_insert_of_notMem h]; push_cast; ring

/-- One move preserves agreement on `R` when the ant stands in `R`. -/
theorem step_equiv (tr : Table) {R : ℤ × ℤ → Prop} {s u : Ant} (h : Equiv R s u) (hp : R u.p) :
    Equiv R (step tr s) (step tr u) ∧ ((s.p, s.t) ∈ s.blk ↔ (u.p, u.t) ∈ u.blk) := by
  obtain ⟨hp', ht, hd, ha⟩ := h
  have hc : (s.p, s.t) ∈ s.blk ↔ (u.p, u.t) ∈ u.blk := by
    rw [hp', ht]; exact ha (u.p, u.t) hp
  refine ⟨?_, hc⟩
  unfold step
  by_cases hs : (s.p, s.t) ∈ s.blk
  · have hu : (u.p, u.t) ∈ u.blk := hc.mp hs
    simp only [hs, hu, ↓reduceIte]
    refine ⟨by rw [hp', ht, hd], by rw [ht, hd], by rw [ht, hd], fun x hxR => ?_⟩
    simp only [Finset.mem_erase, hp', ht, ha x hxR]
  · have hu : (u.p, u.t) ∉ u.blk := fun h => hs (hc.mpr h)
    simp only [hs, hu, ↓reduceIte]
    refine ⟨by rw [hp', ht, hd], by rw [ht, hd], by rw [ht, hd], fun x hxR => ?_⟩
    simp only [Finset.mem_insert, hp', ht, ha x hxR]

/-- Agreement along a run whose trajectory (for the second state) stays in `R`. -/
theorem run_equiv (tr : Table) {R : ℤ × ℤ → Prop} {s u : Ant} (h : Equiv R s u) :
    ∀ m, (∀ i < m, R (run tr u i).p) →
      Equiv R (run tr s m) (run tr u m) ∧
        ((run tr s m).blk.card : ℤ) - s.blk.card = (run tr u m).blk.card - u.blk.card := by
  intro m
  induction m with
  | zero => intro _; exact ⟨h, by simp [run]⟩
  | succ m ih =>
    intro htr
    obtain ⟨he, hc⟩ := ih (fun i hi => htr i (by omega))
    obtain ⟨he', hcol⟩ := step_equiv tr he (htr m (by omega))
    refine ⟨he', ?_⟩
    have hif : (if ((run tr s m).p, (run tr s m).t) ∈ (run tr s m).blk then (-1 : ℤ) else 1) =
        if ((run tr u m).p, (run tr u m).t) ∈ (run tr u m).blk then -1 else 1 :=
      if_congr hcol rfl rfl
    rw [run_succ, run_succ, card_step, card_step, hif]
    linarith

/-- Executable check that the ant stays in the region `A` during the first `n` moves. -/
def trajOK (tr : Table) (A : ℤ × ℤ → Bool) : ℕ → Ant → Bool
  | 0, _ => true
  | n + 1, s => A s.p && trajOK tr A n (step tr s)

theorem trajOK_spec (tr : Table) (A : ℤ × ℤ → Bool) :
    ∀ n (s : Ant), trajOK tr A n s = true → ∀ j < n, A (run tr s j).p = true := by
  intro n
  induction n with
  | zero => intro s _ j hj; omega
  | succ n ih =>
    intro s h j hj
    simp only [trajOK, Bool.and_eq_true] at h
    rcases j with _ | j
    · exact h.1
    · rw [run_succ']
      exact ih _ h.2 j (by omega)

/-! ## The highway lemma -/

section Highway

variable (tr : Table) (A : ℤ × ℤ → Prop) (H0 : Ant) (P : ℕ) (v : ℤ × ℤ)

/-- The hypotheses on the canonical highway state `H0` (ant in the cell `0`): during one period
of `P` moves the ant stays in the region `A`; after it the ant is in the cell `v` on a tile of
the same type with the same heading, and on the translated region `v + A` the colours are those
of `H0` translated by `v`; the region is forward closed (`v + A ⊆ A`). -/
structure HighwayData : Prop where
  forward : ∀ c, A c → A (c + v)
  p0 : H0.p = 0
  traj : ∀ j < P, A (run tr H0 j).p
  pP : (run tr H0 P).p = v
  tP : (run tr H0 P).t = H0.t
  dP : (run tr H0 P).d = H0.d
  agree : Agree (fun c => A (c - v)) (run tr H0 P).blk (shift v H0).blk

variable {tr A H0 P v}

/-- The region `A` translated by `q`. -/
def reg (A : ℤ × ℤ → Prop) (q : ℤ × ℤ) : ℤ × ℤ → Prop := fun c => A (c - q)

theorem shift_traj (hd : HighwayData tr A H0 P v) (q : ℤ × ℤ) :
    ∀ i < P, reg A q (run tr (shift q H0) i).p := by
  intro i hi
  rw [run_shift]
  simp only [reg, shift, add_sub_cancel_right]
  exact hd.traj i hi

/-- One period: agreement with the translated canonical state is carried from `q` to `q + v`. -/
theorem period (hd : HighwayData tr A H0 P v) {s : Ant} {q : ℤ × ℤ}
    (h : Equiv (reg A q) s (shift q H0)) :
    Equiv (reg A (q + v)) (run tr s P) (shift (q + v) H0) := by
  obtain ⟨he, -⟩ := run_equiv tr h P (shift_traj hd q)
  rw [run_shift] at he
  obtain ⟨hp, htt, hdd, ha⟩ := he
  have hsub : ∀ c, reg A (q + v) c → reg A q c := by
    intro c hc
    have := hd.forward _ hc
    have e : c - (q + v) + v = c - q := by abel
    rwa [e] at this
  refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
  · rw [hp]; simp only [shift, hd.pP, hd.p0, zero_add]; abel
  · rw [htt]; simp only [shift, hd.tP]
  · rw [hdd]; simp only [shift, hd.dP]
  · rw [ha x (hsub _ hx), mem_shift_blk, mem_shift_blk]
    have := hd.agree (x.1 - q, x.2) (by simpa [reg, sub_sub] using hx)
    rw [this, mem_shift_blk, sub_sub]

variable (S : ℕ → Ant)

/-- Agreement at every period. -/
theorem periods (hd : HighwayData tr A H0 P v) (hS : ∀ n, S (n + 1) = step tr (S n))
    (T : ℕ) (q : ℤ × ℤ) (h0 : Equiv (reg A q) (S T) (shift q H0)) :
    ∀ k : ℕ, Equiv (reg A (q + (k : ℤ) • v)) (S (T + P * k)) (shift (q + (k : ℤ) • v) H0) := by
  have hrun : ∀ n m, S (n + m) = run tr (S n) m := by
    intro n m
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, hS, ih, run_succ]
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := period hd ih
    rw [← hrun] at this
    have e1 : q + (((k + 1 : ℕ) : ℤ)) • v = q + (k : ℤ) • v + v := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    have e2 : T + P * (k + 1) = T + P * k + P := by ring
    rw [e1, e2]; exact this

/-- **Highway lemma.** From time `T` on, the black-tile count grows by `#(run H0 P) - #H0` and
the ant moves by `v` every `P` moves. -/
theorem highway (hd : HighwayData tr A H0 P v) (hS : ∀ n, S (n + 1) = step tr (S n))
    (T : ℕ) (q : ℤ × ℤ) (h0 : Equiv (reg A q) (S T) (shift q H0)) (hP : 0 < P) :
    ∀ n, T ≤ n →
      ((S (n + P)).blk.card : ℤ) = (S n).blk.card + ((run tr H0 P).blk.card - H0.blk.card) ∧
        (S (n + P)).p = (S n).p + v := by
  have hrun : ∀ n m, S (n + m) = run tr (S n) m := by
    intro n m
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, hS, ih, run_succ]
  have hper := periods S hd hS T q h0
  have inside : ∀ k j, j ≤ P →
      ((S (T + P * k + j)).blk.card : ℤ) - (S (T + P * k)).blk.card =
          (run tr H0 j).blk.card - H0.blk.card ∧
        (S (T + P * k + j)).p = q + (k : ℤ) • v + (run tr H0 j).p := by
    intro k j hj
    obtain ⟨he, hc⟩ := run_equiv tr (hper k) j
      (fun i hi => shift_traj hd _ i (by omega))
    rw [run_shift, card_shift, card_shift] at hc
    rw [run_shift] at he
    rw [hrun]
    refine ⟨hc, ?_⟩
    rw [he.1]; simp only [shift]; abel
  intro n hn
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < P ∧ n = T + P * k + j :=
    ⟨(n - T) / P, (n - T) % P, Nat.mod_lt _ hP, by
      have := Nat.div_add_mod (n - T) P; omega⟩
  have e1 := inside k j hj.le
  have e2 := inside (k + 1) j hj.le
  have e3 := inside k P le_rfl
  have hidx : T + P * k + j + P = T + P * (k + 1) + j := by ring
  have hidx' : T + P * k + P = T + P * (k + 1) := by ring
  rw [hidx]
  rw [hidx'] at e3
  refine ⟨by linarith [e1.1, e2.1, e3.1], ?_⟩
  rw [e2.2, e1.2]; push_cast; rw [add_smul, one_smul]; abel

end Highway

end Tiling
