import Mathlib.Tactic

/-!
# Langton's ant on `ℤ × ℤ`: the faithful model and the generic highway lemma

A state is a finite set `blk` of black cells, the ant's position `p` and its direction `d`
(`0, 1, 2, 3` = east, north, west, south; the step vectors are `(1,0), (0,1), (-1,0), (0,-1)`).

`step tw`: on a white cell the ant turns by `tw` quarter turns (counterclockwise), on a black
cell by `4 - tw`; the cell's colour is flipped; then the ant moves one cell forward.
`tw = 3` is the classic ant (right on white, left on black); `tw = 1` is its mirror image.
-/

namespace Langton

/-- The step vector of direction `d` (taken mod 4). -/
def dirVec (d : ℕ) : ℤ × ℤ :=
  match d % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

/-- A state of one ant. -/
structure Ant where
  blk : Finset (ℤ × ℤ)
  p : ℤ × ℤ
  d : ℕ
deriving DecidableEq

/-- One move of the ant. -/
def step (tw : ℕ) (s : Ant) : Ant :=
  if s.p ∈ s.blk then
    ⟨s.blk.erase s.p, s.p + dirVec ((s.d + (4 - tw)) % 4), (s.d + (4 - tw)) % 4⟩
  else
    ⟨insert s.p s.blk, s.p + dirVec ((s.d + tw) % 4), (s.d + tw) % 4⟩

/-- `n` moves. -/
def run (tw : ℕ) (s : Ant) : ℕ → Ant
  | 0 => s
  | n + 1 => step tw (run tw s n)

theorem run_zero (tw : ℕ) (s : Ant) : run tw s 0 = s := rfl
theorem run_succ (tw : ℕ) (s : Ant) (n : ℕ) : run tw s (n + 1) = step tw (run tw s n) := rfl

theorem run_add (tw : ℕ) (s : Ant) (m n : ℕ) : run tw s (m + n) = run tw (run tw s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, run_succ, run_succ, ih]

/-! ## Translation -/

/-- Translate a whole state by `v`. -/
def shift (v : ℤ × ℤ) (s : Ant) : Ant :=
  ⟨s.blk.map (addRightEmbedding v), s.p + v, s.d⟩

theorem mem_shift_blk {v c : ℤ × ℤ} {s : Ant} : c ∈ (shift v s).blk ↔ c - v ∈ s.blk := by
  simp only [shift, Finset.mem_map, addRightEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨c - v, h, by abel⟩

theorem step_shift (tw : ℕ) (v : ℤ × ℤ) (s : Ant) : step tw (shift v s) = shift v (step tw s) := by
  have hm : s.p + v ∈ s.blk.map (addRightEmbedding v) ↔ s.p ∈ s.blk := by
    simp [Finset.mem_map]
  unfold step shift
  simp only [hm]
  split_ifs with h
  · simp only [Ant.mk.injEq, and_true]
    refine ⟨?_, by abel⟩
    ext c; simp only [Finset.mem_erase, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · rintro ⟨hne, a, ha, rfl⟩; exact ⟨a, ⟨fun h' => hne (by rw [h']), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hne, ha⟩, rfl⟩; exact ⟨fun h' => hne (add_right_cancel h'), a, ha, rfl⟩
  · simp only [Ant.mk.injEq, and_true]
    refine ⟨?_, by abel⟩
    ext c; simp only [Finset.mem_insert, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨s.p, Or.inl rfl, rfl⟩
      · exact ⟨a, Or.inr ha, rfl⟩
    · rintro ⟨a, (rfl | ha), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ha, rfl⟩

theorem run_shift (tw : ℕ) (v : ℤ × ℤ) (s : Ant) (n : ℕ) :
    run tw (shift v s) n = shift v (run tw s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, run_succ, ih, step_shift]

theorem card_shift (v : ℤ × ℤ) (s : Ant) : (shift v s).blk.card = s.blk.card := by
  simp [shift]

/-! ## Agreement on a region -/

/-- `b₁` and `b₂` have the same cells in the region `R`. -/
def Agree (R : ℤ × ℤ → Prop) (b₁ b₂ : Finset (ℤ × ℤ)) : Prop :=
  ∀ c, R c → (c ∈ b₁ ↔ c ∈ b₂)

/-- Same position and direction, same colours on `R`. -/
def Equiv (R : ℤ × ℤ → Prop) (s t : Ant) : Prop :=
  s.p = t.p ∧ s.d = t.d ∧ Agree R s.blk t.blk

theorem Agree.mono {R R' : ℤ × ℤ → Prop} {b₁ b₂ : Finset (ℤ × ℤ)} (h : Agree R b₁ b₂)
    (hR : ∀ c, R' c → R c) : Agree R' b₁ b₂ := fun c hc => h c (hR c hc)

theorem Agree.trans {R : ℤ × ℤ → Prop} {b₁ b₂ b₃ : Finset (ℤ × ℤ)} (h₁ : Agree R b₁ b₂)
    (h₂ : Agree R b₂ b₃) : Agree R b₁ b₃ := fun c hc => (h₁ c hc).trans (h₂ c hc)

/-- A finite check for agreement. -/
theorem agree_of_filter {R : ℤ × ℤ → Prop} [DecidablePred R] {b₁ b₂ : Finset (ℤ × ℤ)}
    (h : b₁.filter R = b₂.filter R) : Agree R b₁ b₂ := by
  intro c hc
  have := congrArg (c ∈ ·) h
  simpa [Finset.mem_filter, hc] using this

/-- The change of the number of black cells in one move. -/
theorem card_step (tw : ℕ) (s : Ant) :
    ((step tw s).blk.card : ℤ) = s.blk.card + if s.p ∈ s.blk then -1 else 1 := by
  unfold step
  split_ifs with h
  · rw [Finset.card_erase_of_mem h]
    have : 0 < s.blk.card := Finset.card_pos.mpr ⟨_, h⟩
    push_cast [Nat.cast_sub (by omega : 1 ≤ s.blk.card)]; ring
  · rw [Finset.card_insert_of_notMem h]; push_cast; ring

/-- One move preserves agreement on `R` when the ant stands in `R`. -/
theorem step_equiv (tw : ℕ) {R : ℤ × ℤ → Prop} {s t : Ant} (h : Equiv R s t) (hp : R t.p) :
    Equiv R (step tw s) (step tw t) ∧
      (s.p ∈ s.blk ↔ t.p ∈ t.blk) := by
  obtain ⟨hp', hd, ha⟩ := h
  have hc : s.p ∈ s.blk ↔ t.p ∈ t.blk := by rw [hp']; exact ha t.p hp
  refine ⟨?_, hc⟩
  unfold step
  by_cases hs : s.p ∈ s.blk
  · have ht : t.p ∈ t.blk := hc.mp hs
    simp only [hs, ht, ↓reduceIte]
    refine ⟨by rw [hp', hd], by rw [hd], fun c hcR => ?_⟩
    simp only [Finset.mem_erase, hp', ha c hcR]
  · have ht : t.p ∉ t.blk := fun h => hs (hc.mpr h)
    simp only [hs, ht, ↓reduceIte]
    refine ⟨by rw [hp', hd], by rw [hd], fun c hcR => ?_⟩
    simp only [Finset.mem_insert, hp', ha c hcR]

/-- Agreement along a run whose trajectory (for the second state) stays in `R`; the black-cell
counts change by the same amount. -/
theorem run_equiv (tw : ℕ) {R : ℤ × ℤ → Prop} {s t : Ant} (h : Equiv R s t) :
    ∀ m, (∀ i < m, R (run tw t i).p) →
      Equiv R (run tw s m) (run tw t m) ∧
        ((run tw s m).blk.card : ℤ) - s.blk.card = (run tw t m).blk.card - t.blk.card := by
  intro m
  induction m with
  | zero => intro _; exact ⟨h, by simp [run]⟩
  | succ m ih =>
    intro htr
    obtain ⟨he, hc⟩ := ih (fun i hi => htr i (by omega))
    obtain ⟨he', hcol⟩ := step_equiv tw he (htr m (by omega))
    refine ⟨he', ?_⟩
    have hif : (if (run tw s m).p ∈ (run tw s m).blk then (-1 : ℤ) else 1) =
        if (run tw t m).p ∈ (run tw t m).blk then -1 else 1 := if_congr hcol rfl rfl
    rw [run_succ, run_succ, card_step, card_step, hif]
    linarith

/-- Executable check that the ant stays in the region `A` during the first `n` moves. -/
def trajOK (tw : ℕ) (A : ℤ × ℤ → Bool) : ℕ → Ant → Bool
  | 0, _ => true
  | n + 1, s => A s.p && trajOK tw A n (step tw s)

theorem trajOK_spec (tw : ℕ) (A : ℤ × ℤ → Bool) :
    ∀ n (s : Ant), trajOK tw A n s = true → ∀ j < n, A (run tw s j).p = true := by
  intro n
  induction n with
  | zero => intro s _ j hj; omega
  | succ n ih =>
    intro s h j hj
    simp only [trajOK, Bool.and_eq_true] at h
    rcases j with _ | j
    · exact h.1
    · rw [Nat.add_comm, run_add]
      exact ih _ h.2 j (by omega)

/-! ## The highway lemma -/

section Highway

variable (tw : ℕ) (A : ℤ × ℤ → Prop) (H0 : Ant) (P : ℕ) (v : ℤ × ℤ)

/-- The hypotheses on the canonical highway state `H0` (ant at the origin): during one period
of `P` moves the ant stays in the region `A`; after it the ant is at `v` with the same direction,
and on the translated region `v + A` the colours are those of `H0` translated by `v`; the region
is forward closed (`v + A ⊆ A`). -/
structure HighwayData : Prop where
  forward : ∀ c, A c → A (c + v)
  p0 : H0.p = 0
  traj : ∀ j < P, A (run tw H0 j).p
  pP : (run tw H0 P).p = v
  dP : (run tw H0 P).d = H0.d
  agree : Agree (fun c => A (c - v)) (run tw H0 P).blk (shift v H0).blk

variable {tw A H0 P v}

/-- The region `A` translated by `q`. -/
def reg (A : ℤ × ℤ → Prop) (q : ℤ × ℤ) : ℤ × ℤ → Prop := fun c => A (c - q)

theorem shift_traj (hd : HighwayData tw A H0 P v) (q : ℤ × ℤ) :
    ∀ i < P, reg A q (run tw (shift q H0) i).p := by
  intro i hi
  rw [run_shift]
  simp only [reg, shift, add_sub_cancel_right]
  exact hd.traj i hi

/-- One period: agreement with the translated canonical state is carried from `q` to `q + v`. -/
theorem period (hd : HighwayData tw A H0 P v) {s : Ant} {q : ℤ × ℤ}
    (h : Equiv (reg A q) s (shift q H0)) :
    Equiv (reg A (q + v)) (run tw s P) (shift (q + v) H0) := by
  obtain ⟨he, -⟩ := run_equiv tw h P (shift_traj hd q)
  rw [run_shift] at he
  obtain ⟨hp, hdd, ha⟩ := he
  have hsub : ∀ c, reg A (q + v) c → reg A q c := by
    intro c hc
    have := hd.forward _ hc
    have e : c - (q + v) + v = c - q := by abel
    rwa [e] at this
  refine ⟨?_, ?_, fun c hc => ?_⟩
  · rw [hp]; simp only [shift, hd.pP, hd.p0, zero_add]; abel
  · rw [hdd]; simp only [shift, hd.dP]
  · rw [ha c (hsub c hc), mem_shift_blk, mem_shift_blk]
    have := hd.agree (c - q) (by simpa [reg, sub_sub] using hc)
    rw [this, mem_shift_blk, sub_sub]

variable (S : ℕ → Ant)

/-- Agreement at every period. -/
theorem periods (hd : HighwayData tw A H0 P v) (hS : ∀ n, S (n + 1) = step tw (S n))
    (T : ℕ) (q : ℤ × ℤ) (h0 : Equiv (reg A q) (S T) (shift q H0)) :
    ∀ k : ℕ, Equiv (reg A (q + (k : ℤ) • v)) (S (T + P * k)) (shift (q + (k : ℤ) • v) H0) := by
  have hrun : ∀ n m, S (n + m) = run tw (S n) m := by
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

/-- **Highway lemma.** From time `T` on, the black-cell count grows by
`#(run H0 P) - #H0` and the ant moves by `v` every `P` moves. -/
theorem highway (hd : HighwayData tw A H0 P v) (hS : ∀ n, S (n + 1) = step tw (S n))
    (T : ℕ) (q : ℤ × ℤ) (h0 : Equiv (reg A q) (S T) (shift q H0)) (hP : 0 < P) :
    ∀ n, T ≤ n →
      ((S (n + P)).blk.card : ℤ) = (S n).blk.card + ((run tw H0 P).blk.card - H0.blk.card) ∧
        (S (n + P)).p = (S n).p + v := by
  have hrun : ∀ n m, S (n + m) = run tw (S n) m := by
    intro n m
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, hS, ih, run_succ]
  have hper := periods S hd hS T q h0
  -- inside a period
  have inside : ∀ k j, j ≤ P →
      ((S (T + P * k + j)).blk.card : ℤ) - (S (T + P * k)).blk.card =
          (run tw H0 j).blk.card - H0.blk.card ∧
        (S (T + P * k + j)).p = q + (k : ℤ) • v + (run tw H0 j).p := by
    intro k j hj
    obtain ⟨he, hc⟩ := run_equiv tw (hper k) j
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

end Langton
