import OeisProofs.A268857.Compute

/-!
# A268857: the population of the R-pentomino is 116 from generation 1103 on

* `a268857_values`: `a(0..71)` are the DATA of the OEIS entry (this pins the offset: `a(0) = 5`
  is the initial R-pentomino).
* `a268857_stable : ∀ n, 1103 ≤ n → a268857 n = 116`.
* `a268857_sharp : a268857 1102 = 118`, so `1103` is the first index of the constant tail
  (`a268857_stable_iff`).
* `run_1103`: at generation 1103 the pattern is the union of the 25 pieces of `Data.lean`, and
  `a268857_evolve`: from then on it evolves piece by piece forever.
-/

namespace OeisA268857

open Life Life.Fast

theorem rep0 : Rep Rpent (enc R0) := by
  rw [Rpent_eq]; exact rep_enc R0_inside R0_valid

theorem a268857_values : (List.range 72).map a268857 = DATA := by
  apply List.ext_getElem
  · simp [DATA]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    exact goC_spec DATA data_chk rep0 i h2

theorem main_facts : (run Rpent 1102).card = 118 ∧ run Rpent 1103 = U (ps.map PD.F) := by
  have h := run_chk
  unfold runChk at h
  rcases hg : go 1102 (enc R0) with _ | M
  · rw [hg] at h; exact absurd h (by simp)
  rw [hg] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hpc, hst⟩ := h
  have r1 := go_rep 1102 rep0 hg
  refine ⟨by rw [card_of_rep r1, hpc], ?_⟩
  have r2 : Rep (run Rpent 1103) (enc L1103) := fstep_rep r1 hst
  rw [rep_unique r2 (rep_enc L1103_inside L1103_valid), L1103, ← U_toFinset, List.map_map]
  rfl

theorem a268857_sharp : a268857 1102 = 118 := main_facts.1

/-- The configuration at generation 1103 is the union of the 25 pieces. -/
theorem run_1103 : run Rpent 1103 = U (ps.map PD.F) := main_facts.2

/-- After generation 1103 the pieces evolve independently, forever. -/
theorem a268857_evolve (t : ℕ) :
    run Rpent (1103 + t) = U ((ps.map PD.F).map fun P => run P t) := by
  rw [run_add, run_1103, decomp_run ps_ok ps_sep]

theorem a268857_stable : ∀ n, 1103 ≤ n → a268857 n = 116 := by
  intro n hn
  unfold a268857
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [run_add, run_1103, decomp_card ps_ok ps_sep, ps_card]

theorem a268857_1102_ne : a268857 1102 ≠ 116 := by rw [a268857_sharp]; decide

/-- The population is eventually constant from index `m` on iff `m ≥ 1103`. -/
theorem a268857_stable_iff (m : ℕ) : (∀ n, m ≤ n → a268857 n = 116) ↔ 1103 ≤ m := by
  constructor
  · intro h
    by_contra hm
    exact a268857_1102_ne (h 1102 (by omega))
  · intro hm n hn
    exact a268857_stable n (by omega)

end OeisA268857

namespace OeisA268857
open Life

/-! Sanity checks of the faithful model on small patterns. -/

/-- A blinker oscillates with period 2. -/
example : run {(0, 0), (1, 0), (2, 0)} 1 = {(1, -1), (1, 0), (1, 1)} ∧
    run {(0, 0), (1, 0), (2, 0)} 2 = {(0, 0), (1, 0), (2, 0)} := by decide +kernel

/-- A block is still. -/
example : step {(0, 0), (1, 0), (0, 1), (1, 1)} = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
  decide +kernel

/-- A glider moves by `(1, 1)` every 4 generations. -/
example : run {(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)} 4 =
    shift (1, 1) {(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)} := by decide +kernel

end OeisA268857
