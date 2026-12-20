import OeisProofs.A326352.Compute

/-!
# A326352: the highway formula

OEIS A326352, FORMULA (Rémy Sigrist, Jul 28 2019): "a(n + 104) = a(n) + 24 for any n >= 14373."

* `a326352_formula`: exactly this.
* `a326352_sharp`: it fails at `n = 14372` (`a(14372) = 2243`, `a(14476) = 2265`).

Proof: the kernel computation `runAll_eq` checks the formula on `[14373, 14687]` and shows that
at time 14687 ant 1 (at `(-221, -225)`, facing east) sees the canonical pattern `pat1` on the
half-plane `x ≤ -218`, and ant 2 (at `(49, -21)`, facing east) sees `pat2` on `x ≥ 47`. Ant 1's
highway moves by `(-2, -2)`, ant 2's by `(2, -2)` per 104 iterations, so the two regions
`x ≤ -218 - 2k` and `x ≥ 47 + 2k` stay disjoint; `Langton.highway2` concludes.
-/

namespace OeisA326352

open Langton

/-- The run. -/
def X (n : ℕ) : Ant2 := run2 1 start n

theorem X_succ (n : ℕ) : X (n + 1) = step2 1 (X n) := rfl

theorem X_add (n m : ℕ) : run2 1 (X n) m = X (n + m) := by
  rw [X, X, run2_add]

theorem card_X (n : ℕ) : a326352 n = (X n).blk.card := rfl

theorem rep0 : Rep2 B2 start e0 :=
  ⟨by decide, by decide, by decide, by decide, by simp [start, Box.cell, B2, e0],
    by simp [start, Box.cell, B2, e0], rfl, by decide, rfl, by decide, rfl, fun c => by simp [start, e0]⟩

theorem hdata1 : HighwayData 1 (fun c => AB1 c = true) G1 104 (-2, -2) where
  forward := by
    intro c hc
    simp only [AB1, decide_eq_true_eq, Prod.fst_add] at hc ⊢
    omega
  p0 := rfl
  traj := trajOK_spec 1 AB1 104 G1 canon1_traj
  pP := canon1_end.1
  dP := by rw [canon1_end.2.1]; rfl
  agree := agree_of_filter canon1_agree

theorem hdata2 : HighwayData 1 (fun c => AB2 c = true) G2 104 (2, -2) where
  forward := by
    intro c hc
    simp only [AB2, decide_eq_true_eq, Prod.fst_add] at hc ⊢
    omega
  p0 := rfl
  traj := trajOK_spec 1 AB2 104 G2 canon2_traj
  pP := canon2_end.1
  dP := by rw [canon2_end.2.1]; rfl
  agree := agree_of_filter canon2_agree

/-- Everything the computation certifies, in terms of the faithful run. -/
theorem facts :
    (X 14372).blk.card = 2243 ∧ (X 14476).blk.card = 2265 ∧
      (∀ j ≤ 314, (X (14373 + j + 104)).blk.card = (X (14373 + j)).blk.card + 24) ∧
      Equiv (reg (fun c => AB1 c = true) (-221, -225)) (X 14687).v1 (shift (-221, -225) G1) ∧
      Equiv (reg (fun c => AB2 c = true) (49, -21)) (X 14687).v2 (shift (49, -21) G2) := by
  have h := runAll_eq
  unfold runAll at h
  rcases h1 : goT B2 1 14372 e0 with _ | e1
  · simp [h1] at h
  simp only [h1] at h
  rcases h2 : goT B2 1 104 e1 with _ | e2
  · simp [h2] at h
  simp only [h2] at h
  rcases h3 : goT B2 1 1 e1 with _ | f1
  · simp [h3] at h
  rcases h4 : goT B2 1 1 e2 with _ | f2
  · simp [h3, h4] at h
  simp only [h3, h4] at h
  rcases h5 : goT B2 1 314 f1 with _ | hh
  · simp [h5] at h
  simp only [h5] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hc1, hc2⟩, hgc, ⟨⟨⟨⟨⟨⟨hx1, hy1⟩, hd1⟩, hx2⟩, hy2⟩, hd2⟩, hr1⟩, hr2⟩ := h
  have r1 : Rep2 B2 (X 14372) e1 := goT_rep 14372 rep0 h1
  have r2 : Rep2 B2 (X 14476) e2 := by
    have := goT_rep 104 r1 h2; rwa [X_add] at this
  have r3 : Rep2 B2 (X 14373) f1 := by
    have := goT_rep 1 r1 h3; rwa [X_add] at this
  have r4 : Rep2 B2 (X 14477) f2 := by
    have := goT_rep 1 r2 h4; rwa [X_add] at this
  have r5 : Rep2 B2 (X 14687) hh := by
    have := goT_rep 314 r3 h5; rwa [X_add] at this
  have c_of : ∀ {Y : Ant2} {e : FS2}, Rep2 B2 Y e → Y.blk.card = e.c := by
    intro Y e hr; exact hr.2.2.2.2.2.2.2.2.2.2.1.symm
  refine ⟨by rw [c_of r1, hc1], by rw [c_of r2, hc2], ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨a, b, ra, rb, hab⟩ := goT2_spec 314 hgc r3 r4 j hj
    rw [X_add] at ra rb
    have e : 14477 + j = 14373 + j + 104 := by ring
    rw [e] at rb
    simp only [okC, beq_iff_eq] at hab
    rw [c_of ra, c_of rb, hab]
  · have hv := r5.v1
    have hp : (X 14687).v1.p = (-221, -225) := by
      rw [hv.2.2.1]; simp only [FS2.f1, hx1, hy1]; rfl
    refine ⟨by rw [hp]; simp [shift, G1], by rw [hv.2.2.2.1]; simp [FS2.f1, hd1, G1, shift],
      ?_⟩
    have := agree_of_checkReg 0 hv hr1 (by decide) (by decide) (by
      intro c hc h1 h2 h3 h4
      simp only [FS2.f1, hx1, hy1, AB1, B2, Box.cell, decide_eq_true_eq, Prod.fst_sub] at *
      omega)
    rw [hp] at this
    exact this
  · have hv := r5.v2
    have hp : (X 14687).v2.p = (49, -21) := by
      rw [hv.2.2.1]; simp only [FS2.f2, hx2, hy2]; rfl
    refine ⟨by rw [hp]; simp [shift, G2], by rw [hv.2.2.2.1]; simp [FS2.f2, hd2, G2, shift],
      ?_⟩
    have := agree_of_checkReg 0 hv hr2 (by decide) (by decide) (by
      intro c hc h1 h2 h3 h4
      simp only [FS2.f2, hx2, hy2, AB2, B2, Box.cell, decide_eq_true_eq, Prod.fst_sub] at *
      omega)
    rw [hp] at this
    exact this

/-- The two highway regions stay disjoint for ever. -/
theorem disjoint : ∀ k : ℕ, ∀ c,
    reg (fun c => AB1 c = true) ((-221, -225) + (k : ℤ) • (-2, -2)) c →
      reg (fun c => AB2 c = true) ((49, -21) + (k : ℤ) • (2, -2)) c → False := by
  intro k c h1 h2
  simp only [reg, AB1, AB2, decide_eq_true_eq, Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
    smul_eq_mul] at h1 h2
  omega

/-- **A326352**: `a(n + 104) = a(n) + 24` for `n ≥ 14373`. -/
theorem a326352_formula (n : ℕ) (hn : 14373 ≤ n) : a326352 (n + 104) = a326352 n + 24 := by
  rw [card_X, card_X]
  by_cases h : n ≤ 14687
  · obtain ⟨j, rfl⟩ : ∃ j, n = 14373 + j := ⟨n - 14373, by omega⟩
    exact facts.2.2.1 j (by omega)
  · have := highway2 hdata1 hdata2 X X_succ 14687 (-221, -225) (49, -21) disjoint
      facts.2.2.2.1 facts.2.2.2.2 (by norm_num) n (by omega)
    rw [canon1_end.2.2.1, canon1_end.2.2.2, canon2_end.2.2.1, canon2_end.2.2.2] at this
    have : ((X (n + 104)).blk.card : ℤ) = (X n).blk.card + 24 := by rw [this]; ring
    exact_mod_cast this

/-- The bound is sharp: the formula fails at `n = 14372`. -/
theorem a326352_sharp : a326352 14372 = 2243 ∧ a326352 (14372 + 104) = 2265 ∧
    a326352 (14372 + 104) ≠ a326352 14372 + 24 := by
  rw [card_X, card_X, show 14372 + 104 = 14476 from rfl, facts.1, facts.2.1]
  norm_num

end OeisA326352
