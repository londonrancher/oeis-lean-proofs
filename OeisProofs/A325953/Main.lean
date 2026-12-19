import OeisProofs.A325953.Compute

/-!
# A325953: the eventual formula

OEIS A325953:
* FORMULA (Jinyuan Wang, Jul 13 2025): "a(n) = a(n-28) + 4 for n >= 93504."
* COMMENT (Charlie Neder, Jun 10 2019): "The first differences of this sequence are ultimately
  periodic with period 28 beginning at generation 93475".

Proved here:
* `a325953_formula`: `a(n) = a(n - 28) + 4` for all `n ≥ 93504` (Wang's formula).
* `a325953_sharp`: it fails at `n = 93503` (`a(93475) = 10470`, `a(93503) = 10473`).
* `a325953_diff_periodic`: the first differences `d(i) = a(i+1) - a(i)` satisfy
  `d(i + 28) = d(i)` for all `i ≥ 93476`, and `a325953_diff_sharp`: `d(93503) ≠ d(93475)`.
  (So the periodic part of the forward differences starts at index 93476; Neder's "generation
  93475" is off by one: forward differences are periodic from 93476 and backward differences from 93477; the Lean proves the corrected start.)
-/

namespace OeisA325953

open Langton3

def S (n : ℕ) : Ant3 := run3 start n

theorem S_succ (n : ℕ) : S (n + 1) = step3 (S n) := rfl

theorem S_add (n m : ℕ) : run3 (S n) m = S (n + m) := by rw [S, S, run3_add]

theorem card_S (n : ℕ) : a325953 n = (S n).b1.card := rfl

theorem rep0 : Rep3 B3 start e0 := by
  refine ⟨by decide, by decide, by decide, by simp [start, Box3.cell, B3, e0]; rfl,
    by decide, by decide, by decide, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro x y z _ _ _; simp [start, colour, colourOf, e0, bval]
  · intro c hc; simp [start, colour, colourOf] at hc

theorem hdata : HighwayData (fun c => AB c = true) H0 28 (0, 1, 1) where
  forward := by
    intro c hc
    simp only [AB, decide_eq_true_eq] at hc ⊢
    show 0 ≤ c.2.2 + 1
    omega
  p0 := rfl
  traj := trajOK_spec AB 28 H0 canon_traj
  pP := canon_end.1
  frP := ⟨canon_end.2.1, canon_end.2.2.1, canon_end.2.2.2.1⟩
  agree := agree_of_filter canon_agree.1 canon_agree.2.1 canon_agree.2.2

theorem stepS {n m : ℕ} {E E' : FS3} (h : Rep3 B3 (S n) E) (hg : go3 B3 m E = some E') :
    Rep3 B3 (S (n + m)) E' := by
  have := go3_rep m h hg; rwa [S_add] at this

/-- The certified checkpoint at time 93475. -/
theorem rep93475 : Rep3 B3 (S 93475) E12 := by
  have r0 : Rep3 B3 (S 0) e0 := rep0
  have := stepS (stepS (stepS (stepS (stepS (stepS (stepS (stepS (stepS (stepS (stepS
    (stepS r0 chunk1) chunk2) chunk3) chunk4) chunk5) chunk6) chunk7) chunk8) chunk9) chunk10)
    chunk11) chunk12
  exact this

theorem facts :
    (S 93475).b1.card = 10470 ∧ (S 93503).b1.card = 10473 ∧
      (S 93476).b1.card = 10469 ∧ (S 93504).b1.card = 10473 ∧
      (∀ j ≤ 685, (S (93476 + j + 28)).b1.card = (S (93476 + j)).b1.card + 4) ∧
      Equiv (reg (fun c => AB c = true) (25, 34, 18)) (S 94161) (shift (25, 34, 18) H0) := by
  have h := runAll_eq
  unfold runAll at h
  simp only at h
  rcases h2 : go3 B3 28 E12 with _ | e2
  · simp [h2] at h
  simp only [h2] at h
  rcases h3 : go3 B3 1 E12 with _ | f1
  · simp [h3] at h
  rcases h4 : go3 B3 1 e2 with _ | f2
  · simp [h3, h4] at h
  simp only [h3, h4] at h
  rcases h5 : go3 B3 685 f1 with _ | hh
  · simp [h5] at h
  simp only [h5] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hc1, hc2⟩, ⟨⟨hc3, hc4⟩, hgc⟩, ⟨⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, hf⟩, hr⟩, hu⟩, hreg⟩⟩ := h
  have r1 : Rep3 B3 (S 93475) E12 := rep93475
  have r2 : Rep3 B3 (S 93503) e2 := by
    have := go3_rep 28 r1 h2; rwa [S_add] at this
  have r3 : Rep3 B3 (S 93476) f1 := by
    have := go3_rep 1 r1 h3; rwa [S_add] at this
  have r4 : Rep3 B3 (S 93504) f2 := by
    have := go3_rep 1 r2 h4; rwa [S_add] at this
  have r5 : Rep3 B3 (S 94161) hh := by
    have := go3_rep 685 r3 h5; rwa [S_add] at this
  have c_of : ∀ {s : Ant3} {e : FS3}, Rep3 B3 s e → s.b1.card = e.c := by
    intro s e hr; exact hr.2.2.2.2.2.2.2.2.2.2.1.symm
  refine ⟨by rw [c_of r1, hc1], by rw [c_of r2, hc2], by rw [c_of r3, hc3], by rw [c_of r4, hc4],
    ?_, ?_⟩
  · intro j hj
    obtain ⟨a, b, ra, rb, hab⟩ := go3pair_spec 685 hgc r3 r4 j hj
    rw [S_add] at ra rb
    have e : 93504 + j = 93476 + j + 28 := by ring
    rw [e] at rb
    simp only [okC, beq_iff_eq] at hab
    rw [c_of ra, c_of rb, hab]
  · have hp : (S 94161).p = (25, 34, 18) := by
      rw [r5.2.2.2.1, hx, hy, hz]; rfl
    obtain ⟨-, -, -, -, -, -, -, hfr, hrt, hup, -⟩ := id r5
    refine ⟨by rw [hp]; simp [shift, H0, patAnt], by rw [hfr, hf]; rfl,
      by rw [hrt, hr]; rfl, by rw [hup, hu]; rfl, ?_⟩
    have := agree_of_checkReg3 r5 (0, 0, 1) (0, -1, 0) (1, 0, 0) hreg (by decide) (by decide)
      (by decide) (by
        intro c hc h1 h2 h3 h4 h5 h6
        simp only [hx, hy, hz, AB, B3, Box3.cell, decide_eq_true_eq, Prod.snd_sub,
          Nat.cast_ofNat] at *
        omega)
    rw [hp] at this
    exact this

theorem highway_S : ∀ n, 94161 ≤ n → ((S (n + 28)).b1.card : ℤ) = (S n).b1.card + 4 := by
  intro n hn
  have := (highway3 hdata S S_succ 94161 (25, 34, 18) facts.2.2.2.2.2 (by norm_num) n hn).1
  rw [canon_end.2.2.2.2.1, canon_end.2.2.2.2.2] at this
  rw [this]; norm_num

/-- `a(m + 28) = a(m) + 4` for all `m ≥ 93476`. -/
theorem a325953_shift (m : ℕ) (hm : 93476 ≤ m) : a325953 (m + 28) = a325953 m + 4 := by
  rw [card_S, card_S]
  by_cases h : m ≤ 94161
  · obtain ⟨j, rfl⟩ : ∃ j, m = 93476 + j := ⟨m - 93476, by omega⟩
    exact facts.2.2.2.2.1 j (by omega)
  · exact_mod_cast highway_S m (by omega)

/-- **A325953** (Jinyuan Wang's formula): `a(n) = a(n - 28) + 4` for `n ≥ 93504`. -/
theorem a325953_formula (n : ℕ) (hn : 93504 ≤ n) : a325953 n = a325953 (n - 28) + 4 := by
  have := a325953_shift (n - 28) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 28 ≤ n)] at this

/-- The bound is sharp: the formula fails at `n = 93503`. -/
theorem a325953_sharp : a325953 93503 = 10473 ∧ a325953 (93503 - 28) = 10470 ∧
    a325953 93503 ≠ a325953 (93503 - 28) + 4 := by
  rw [card_S, card_S, show 93503 - 28 = 93475 from rfl, facts.1, facts.2.1]
  norm_num

/-- First differences. -/
def d (i : ℕ) : ℤ := (a325953 (i + 1) : ℤ) - a325953 i

/-- Charlie Neder's comment: the first differences are periodic with period 28 from `i = 93476`
on (forward differences `d(i) = a(i+1) - a(i)`). -/
theorem a325953_diff_periodic (i : ℕ) (hi : 93476 ≤ i) : d (i + 28) = d i := by
  unfold d
  rw [show i + 28 + 1 = (i + 1) + 28 by ring, a325953_shift (i + 1) (by omega),
    a325953_shift i hi]
  push_cast; ring

/-- … and not from `i = 93475`: `d(93503) = 0 ≠ -1 = d(93475)`. -/
theorem a325953_diff_sharp : d 93475 = -1 ∧ d (93475 + 28) = 0 := by
  unfold d
  rw [card_S, card_S, card_S, card_S, show 93475 + 1 = 93476 from rfl,
    show 93475 + 28 = 93503 from rfl, show 93503 + 1 = 93504 from rfl,
    facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1]
  norm_num

end OeisA325953
