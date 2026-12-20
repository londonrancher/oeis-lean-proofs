import OeisProofs.A255938.Compute

/-!
# A255938 and A274369: the highway formulas

OEIS A255938, FORMULA (Andrei Zabolotskii, Jul 05 2016): "a(n+104) = a(n) + 12 for n > 9976."
OEIS A274369, FORMULA (Andrei Zabolotskii, Jul 05 2016): "a(n+104) = a(n) + 2 for n > 9975."

* `a255938_formula`, `a274369_formula`: these, for all `n` above the stated thresholds.
* `a255938_sharp`, `a274369_sharp`: both fail at the threshold itself
  (`a255938 9976 = 716`, `a255938 10080 = 726`; `a274369 9975 = a274369 10079 = -9`).

Proof: the kernel computation `runAll_eq` checks the formulas on `[9976, 10438]` and shows that
at time 10438 the colours in the half-plane `x - y ≥ -28` (relative coordinates `x - y ≥ -6`
around the ant at `(3, -25)`) are the canonical highway pattern `pat`; the canonical computations
`canon_*` and the generic highway lemma `Langton.highway` carry this to all later times.
-/

namespace OeisA255938

open Langton

/-- The run from the empty grid, ant facing west. -/
def S (n : ℕ) : Ant := run 3 (start 2) n

theorem a274369_S (n : ℕ) : a274369 n = (S n).p.1 := rfl

theorem card_S (n : ℕ) : (run 3 (start 2) n).blk.card = (S n).blk.card := rfl

theorem S_succ (n : ℕ) : S (n + 1) = step 3 (S n) := rfl

theorem S_add (n m : ℕ) : run 3 (S n) m = S (n + m) := by
  rw [S, S, run_add]

theorem rep0 : Rep B1 (start 2) e0 := rep_init B1 2 (by norm_num) (by decide) (by decide)

/-- The canonical highway data. -/
theorem hdata : HighwayData 3 (fun c => AB c = true) H0 104 (2, -2) where
  forward := by
    intro c hc
    simp only [AB, decide_eq_true_eq, Prod.fst_add, Prod.snd_add] at hc ⊢
    omega
  p0 := rfl
  traj := trajOK_spec 3 AB 104 H0 canon_traj
  pP := canon_end.1
  dP := by rw [canon_end.2.1]; rfl
  agree := agree_of_filter canon_agree

/-- Everything the computation certifies, in terms of the faithful run. -/
theorem facts :
    (S 9975).p.1 = -9 ∧ (S 10079).p.1 = -9 ∧ (S 9976).blk.card = 716 ∧
      (S 10080).blk.card = 726 ∧
      (∀ j ≤ 462, (S (9976 + j + 104)).p.1 = (S (9976 + j)).p.1 + 2) ∧
      (∀ j ≤ 461, (S (9977 + j + 104)).blk.card = (S (9977 + j)).blk.card + 12) ∧
      Equiv (reg (fun c => AB c = true) (3, -25)) (S 10438) (shift (3, -25) H0) := by
  have h := runAll_eq
  unfold runAll at h
  rcases h1 : go B1 3 9975 e0 with _ | e1
  · simp [h1] at h
  simp only [h1] at h
  rcases h2 : go B1 3 104 e1 with _ | e2
  · simp [h2] at h
  simp only [h2] at h
  rcases h3 : go B1 3 1 e1 with _ | f1
  · simp [h3] at h
  rcases h4 : go B1 3 1 e2 with _ | f2
  · simp [h3, h4] at h
  simp only [h3, h4] at h
  rcases h5 : go B1 3 1 f1 with _ | g1
  · simp [h5] at h
  rcases h6 : go B1 3 1 f2 with _ | g2
  · simp [h5, h6] at h
  simp only [h5, h6] at h
  rcases h7 : go B1 3 461 g1 with _ | hh
  · simp [h7] at h
  simp only [h7] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hpx1, hpx2⟩, ⟨⟨hc1, hc2⟩, hgx⟩, hgc, ⟨⟨hpx, hpy⟩, hd⟩, hreg⟩ := h
  have r1 : Rep B1 (S 9975) e1 := go_rep 9975 rep0 h1
  have r2 : Rep B1 (S 10079) e2 := by
    have := go_rep 104 r1 h2; rwa [S_add] at this
  have r3 : Rep B1 (S 9976) f1 := by
    have := go_rep 1 r1 h3; rwa [S_add] at this
  have r4 : Rep B1 (S 10080) f2 := by
    have := go_rep 1 r2 h4; rwa [S_add] at this
  have r5 : Rep B1 (S 9977) g1 := by
    have := go_rep 1 r3 h5; rwa [S_add] at this
  have r6 : Rep B1 (S 10081) g2 := by
    have := go_rep 1 r4 h6; rwa [S_add] at this
  have r7 : Rep B1 (S 10438) hh := by
    have := go_rep 461 r5 h7; rwa [S_add] at this
  have px_of : ∀ {s : Ant} {e : FS}, Rep B1 s e → s.p.1 = (e.px : ℤ) - 23 := by
    intro s e hr; rw [hr.2.2.1]; rfl
  have c_of : ∀ {s : Ant} {e : FS}, Rep B1 s e → s.blk.card = e.c := by
    intro s e hr; exact hr.2.2.2.2.2.1.symm
  refine ⟨by rw [px_of r1, hpx1]; norm_num, by rw [px_of r2, hpx2]; norm_num,
    by rw [c_of r3, hc1], by rw [c_of r4, hc2], ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨a, b, ra, rb, hab⟩ := go2_spec 462 hgx r3 r4 j hj
    rw [S_add] at ra rb
    have e : 10080 + j = 9976 + j + 104 := by ring
    rw [e] at rb
    simp only [okX, beq_iff_eq] at hab
    rw [px_of ra, px_of rb, hab]; push_cast; ring
  · intro j hj
    obtain ⟨a, b, ra, rb, hab⟩ := go2_spec 461 hgc r5 r6 j hj
    rw [S_add] at ra rb
    have e : 10081 + j = 9977 + j + 104 := by ring
    rw [e] at rb
    simp only [okC, beq_iff_eq] at hab
    rw [c_of ra, c_of rb, hab]
  · have hp : (S 10438).p = (3, -25) := by
      rw [r7.2.2.1, hpx, hpy]; rfl
    refine ⟨by rw [hp]; simp [shift, H0], by rw [r7.2.2.2.1, hd]; rfl, ?_⟩
    have := agree_of_checkReg 0 r7 hreg (by decide) (by decide) (by
      intro c _ h1 h2 h3 h4; simp only [B1] at *; omega)
    rw [hp] at this
    exact this

/-- The highway: from time 10438 on. -/
theorem highway_S : ∀ n, 10438 ≤ n →
    ((S (n + 104)).blk.card : ℤ) = (S n).blk.card + 12 ∧ (S (n + 104)).p = (S n).p + (2, -2) := by
  intro n hn
  have := highway S hdata S_succ 10438 (3, -25) facts.2.2.2.2.2.2 (by norm_num) n hn
  rw [canon_end.2.2.1, canon_end.2.2.2] at this
  exact ⟨by rw [this.1]; norm_num, this.2⟩

/-- **A255938**: `a(n+104) = a(n) + 12` for `n > 9976`. -/
theorem a255938_formula (n : ℕ) (hn : 9976 < n) : a255938 (n + 104) = a255938 n + 12 := by
  rw [a255938_eq, a255938_eq, card_S, card_S]
  by_cases h : n ≤ 10438
  · obtain ⟨j, rfl⟩ : ∃ j, n = 9977 + j := ⟨n - 9977, by omega⟩
    exact facts.2.2.2.2.2.1 j (by omega)
  · have := (highway_S n (by omega)).1
    exact_mod_cast this

/-- The bound in A255938's formula is sharp: it fails at `n = 9976`. -/
theorem a255938_sharp : a255938 9976 = 716 ∧ a255938 (9976 + 104) = 726 ∧
    a255938 (9976 + 104) ≠ a255938 9976 + 12 := by
  rw [a255938_eq, a255938_eq, card_S, card_S, show 9976 + 104 = 10080 from rfl,
    facts.2.2.1, facts.2.2.2.1]
  norm_num

/-- **A274369**: `a(n+104) = a(n) + 2` for `n > 9975`. -/
theorem a274369_formula (n : ℕ) (hn : 9975 < n) : a274369 (n + 104) = a274369 n + 2 := by
  rw [a274369_S, a274369_S]
  by_cases h : n ≤ 10438
  · obtain ⟨j, rfl⟩ : ∃ j, n = 9976 + j := ⟨n - 9976, by omega⟩
    exact facts.2.2.2.2.1 j (by omega)
  · rw [(highway_S n (by omega)).2]; simp

/-- The bound in A274369's formula is sharp: it fails at `n = 9975`. -/
theorem a274369_sharp : a274369 9975 = -9 ∧ a274369 (9975 + 104) = -9 ∧
    a274369 (9975 + 104) ≠ a274369 9975 + 2 := by
  rw [a274369_S, a274369_S, show 9975 + 104 = 10079 from rfl, facts.1, facts.2.1]
  norm_num

end OeisA255938
