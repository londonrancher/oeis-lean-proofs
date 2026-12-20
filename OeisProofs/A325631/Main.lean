import OeisProofs.A325631.Compute

/-!
# A325631: the highway formula (generic part)

`formula_core`: `a(m + 51) = a(m) + 11` for all `m ≥ 1108`; `sharp_core`: it fails at
`m = 1107`. Proof: the kernel computation `runAll_eq` checks the formula on `[1108, 1153]` and
shows that at time 1153 the colours of the tiles in the cells of the half-plane
`0 ≤ 2 x + 0 y` (relative to the ant's cell) form the canonical pattern `pat`; the
canonical computations `canon_*` and the generic highway lemma `Tiling.highway` carry this to
all later times.
-/

namespace OeisA325631

open Tiling

/-- The faithful run. -/
def S (n : ℕ) : Ant := run tr start n

theorem S_succ (n : ℕ) : S (n + 1) = step tr (S n) := rfl

theorem S_add (n m : ℕ) : run tr (S n) m = S (n + m) := by
  rw [S, S, run_add]

theorem rep0 : Rep B1 start e0 := rep_init B1 0 3 (by decide) (by decide) (by decide)

/-- The canonical highway data. -/
theorem hdata : HighwayData tr (fun c => AB c = true) H0 51 (2, 0) where
  forward := by
    intro c hc
    simp only [AB, decide_eq_true_eq, Prod.fst_add, Prod.snd_add] at hc ⊢
    omega
  p0 := rfl
  traj := trajOK_spec tr AB 51 H0 canon_traj
  pP := canon_end.1
  tP := by rw [canon_end.2.1]; rfl
  dP := by rw [canon_end.2.2.1]; rfl
  agree := agree_of_filter canon_agree

/-- Everything the computation certifies, in terms of the faithful run. -/
theorem facts :
    (S 1107).blk.card = 129 ∧ (S 1158).blk.card = 138 ∧
      (∀ j ≤ 45, (S (1108 + j + 51)).blk.card = (S (1108 + j)).blk.card + 11) ∧
      Equiv (reg (fun c => AB c = true) (11, (-3))) (S 1153) (shift (11, (-3)) H0) := by
  have h := runAll_eq
  unfold runAll at h
  rcases h1 : go B1 tr 1107 e0 with _ | e1
  · simp [h1] at h
  simp only [h1] at h
  rcases h2 : go B1 tr 51 e1 with _ | e2
  · simp [h2] at h
  simp only [h2] at h
  rcases h3 : go B1 tr 1 e1 with _ | f1
  · simp [h3] at h
  rcases h4 : go B1 tr 1 e2 with _ | f2
  · simp [h3, h4] at h
  simp only [h3, h4] at h
  rcases h7 : go B1 tr 45 f1 with _ | hh
  · simp [h7] at h
  simp only [h7] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hc1, hc2⟩, hgc, ⟨⟨⟨hpx, hpy⟩, ht⟩, hd⟩, hreg⟩ := h
  have r1 : Rep B1 (S 1107) e1 := go_rep 1107 rep0 h1
  have r2 : Rep B1 (S 1158) e2 := by
    have := go_rep 51 r1 h2; rwa [S_add] at this
  have r3 : Rep B1 (S 1108) f1 := by
    have := go_rep 1 r1 h3; rwa [S_add] at this
  have r4 : Rep B1 (S 1159) f2 := by
    have := go_rep 1 r2 h4; rwa [S_add] at this
  have r7 : Rep B1 (S 1153) hh := by
    have := go_rep 45 r3 h7; rwa [S_add] at this
  have c_of : ∀ {s : Ant} {e : FS}, Rep B1 s e → s.blk.card = e.c := by
    intro s e hr; exact hr.2.2.2.2.2.2.1.symm
  refine ⟨by rw [c_of r1, hc1], by rw [c_of r2, hc2], ?_, ?_⟩
  · intro j hj
    obtain ⟨a, b, ra, rb, hab⟩ := go2_spec 45 hgc r3 r4 j hj
    rw [S_add] at ra rb
    have e : 1159 + j = 1108 + j + 51 := by ring
    rw [e] at rb
    simp only [okC, beq_iff_eq] at hab
    rw [c_of ra, c_of rb, hab]
  · have hp : (S 1153).p = (11, (-3)) := by
      rw [r7.2.2.1, hpx, hpy]; rfl
    refine ⟨by rw [hp]; simp [shift, H0], by rw [r7.2.2.2.1, ht]; rfl,
      by rw [r7.2.2.2.2.2.1, hd]; rfl, ?_⟩
    have := agree_of_checkReg 0 0 r7 hreg (by decide) (by decide) (by
      intro c _ h1 h2 h3 h4; simp only [B1] at *; omega)
    rw [hp] at this
    exact this

/-- The highway: from time 1153 on. -/
theorem highway_S : ∀ n, 1153 ≤ n →
    ((S (n + 51)).blk.card : ℤ) = (S n).blk.card + 11 ∧
      (S (n + 51)).p = (S n).p + (2, 0) := by
  intro n hn
  have := highway S hdata S_succ 1153 (11, (-3)) facts.2.2.2 (by norm_num) n hn
  rw [canon_end.2.2.2.1, canon_end.2.2.2.2] at this
  exact ⟨by rw [this.1]; norm_num, this.2⟩

/-- The formula for all `m ≥ 1108`. -/
theorem formula_core (m : ℕ) (hm : 1108 ≤ m) : (S (m + 51)).blk.card = (S m).blk.card + 11 := by
  by_cases h : m ≤ 1153
  · obtain ⟨j, rfl⟩ : ∃ j, m = 1108 + j := ⟨m - 1108, by omega⟩
    exact facts.2.2.1 j (by omega)
  · have := (highway_S m (by omega)).1
    exact_mod_cast this

/-- The formula fails at `m = 1107`. -/
theorem sharp_core : (S 1107).blk.card = 129 ∧ (S (1107 + 51)).blk.card = 138 ∧
    (S (1107 + 51)).blk.card ≠ (S 1107).blk.card + 11 := by
  rw [show 1107 + 51 = 1158 from rfl, facts.1, facts.2.1]
  norm_num

end OeisA325631
