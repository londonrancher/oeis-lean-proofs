import OeisProofs.A358338_Envelope.Layer

/-!
# A358338: the invariant before an odd record

Fix `D ≥ 3` and the odd record value `m = 2 D - 1`.  We reuse the level `lev D s` of
`OeisProofs.A358338_Envelope.Layer` (defined with `2 D - 1`): the `k`-th departure from `x` has level
`2 D - 1 - x - k` (down move, `1 ≤ x`, `k ≤ x`) or `2 D - x - k` (up move).

A departure is *odd-good* if it leaves `0` at most `D + 1` times, or it is the `D`-th departure
of `D + 1` (level `-2`, landing on `1`), or it leaves `x ≥ 1` at level `≥ -1`.
As long as site `1` has not made its `2 D`-th departure (which lands on `2 D - 1`), every
departure is odd-good, and every position is at most `2 D - 2`.
-/

namespace OeisA358338

/-- A departure that is good for the odd record `2 D - 1`. -/
def GoodO (D s : ℕ) : Prop :=
  (pos s = 0 ∧ dep s 0 ≤ D) ∨ (pos s = D + 1 ∧ dep s (D + 1) + 1 = D) ∨
    (1 ≤ pos s ∧ -1 ≤ lev D s)

/-- Site `1` has not yet made its `2 D`-th departure. -/
def NoRecO (D t : ℕ) : Prop := ∀ s, s < t → ¬ (pos s = 1 ∧ dep s 1 + 1 = 2 * D)

variable {D : ℕ}

/-- What an odd-good jump looks like from its landing site. -/
theorem arrival_casesO (hD : 3 ≤ D) (s : ℕ) (hg : GoodO D s)
    (hn : ¬ (pos s = 1 ∧ dep s 1 + 1 = 2 * D)) :
    pos (s + 1) + 2 ≤ 2 * D ∧
    ((pos s = 0 ∧ lev D s = 2 * (D : ℤ) - pos (s + 1) ∧ pos (s + 1) ≤ D + 1 ∧
        1 ≤ pos (s + 1)) ∨
     (pos (s + 1) = 1 ∧ lev D s = -2) ∨
     (1 ≤ pos s ∧ -1 ≤ lev D s ∧ lev D s + 2 + pos (s + 1) ≤ 2 * (D : ℤ))) := by
  have hf := step_facts D s
  rcases hg with ⟨h0, hd⟩ | ⟨h0, hd⟩ | ⟨h1, hl⟩
  · rw [h0] at hf
    rcases hf with hf | hf
    · omega
    · refine ⟨by omega, Or.inl ⟨h0, ?_, by omega, by omega⟩⟩
      rw [hf.2.2]
      push_cast
      omega
  · rw [h0] at hf
    rcases hf with hf | hf
    · refine ⟨by omega, Or.inr (Or.inl ⟨by omega, ?_⟩)⟩
      rw [hf.2.2.2]
      push_cast
      omega
    · omega
  · by_cases hp1 : pos s = 1
    · have hk : dep s 1 + 1 ≠ 2 * D := fun h => hn ⟨hp1, h⟩
      rw [hp1] at hf
      rcases hf with hf | hf
      · refine ⟨by omega, Or.inr (Or.inr ⟨h1, hl, by omega⟩)⟩
      · refine ⟨by omega, Or.inr (Or.inr ⟨h1, hl, by omega⟩)⟩
    · rcases hf with hf | hf
      · refine ⟨by omega, Or.inr (Or.inr ⟨h1, hl, by omega⟩)⟩
      · refine ⟨by omega, Or.inr (Or.inr ⟨h1, hl, by omega⟩)⟩

/-- **Main invariant (odd records).** Before site `1` makes its `2 D`-th departure, every
departure is odd-good. -/
theorem goodO_of_noRec (hD : 3 ≤ D) (t : ℕ) (ht : NoRecO D t) : ∀ s, s < t → GoodO D s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    have IH : ∀ s', s' < s → GoodO D s' := fun s' h => ih s' h (by omega)
    have hAC : ∀ s', s' < s → _ := fun s' h =>
      arrival_casesO hD s' (IH s' h) (ht s' (by omega))
    have harr := arr_add s (pos s)
    have hds := dep_succ s (pos s)
    simp only [↓reduceIte] at hds
    have hf := step_facts D s
    by_cases hx0 : pos s = 0
    · -- departures from `0`: at most `D` arrivals, from the sites `1, …, D`
      left
      refine ⟨hx0, ?_⟩
      rw [hx0] at harr hds
      simp only [↓reduceIte] at harr
      have hS : ∀ s', s' < s → pos (s' + 1) = 0 → lev D s' ∈
          (Finset.Icc 1 D).image (fun z : ℕ => 2 * (D : ℤ) - 1 - 2 * z) := by
        intro s' hs' hy
        obtain ⟨-, hc⟩ := hAC s' hs'
        rw [Finset.mem_image]
        rcases hc with ⟨-, -, -, h⟩ | ⟨h, -⟩ | ⟨h1, h2, -⟩
        · omega
        · omega
        · refine ⟨pos s', ?_, ?_⟩
          · rcases step_facts D s' with hf' | hf'
            · rw [Finset.mem_Icc]; omega
            · omega
          · rcases step_facts D s' with hf' | hf'
            · rw [hf'.2.2.2]; omega
            · omega
      have h1 := arr_le_card D s 0 _ hS
      have h2 := Finset.card_image_le (s := Finset.Icc 1 D)
        (f := fun z : ℕ => 2 * (D : ℤ) - 1 - 2 * z)
      rw [Nat.card_Icc] at h2
      omega
    · have hx1 : 1 ≤ pos s := by omega
      simp only [hx0, ↓reduceIte, add_zero] at harr
      by_cases hp1 : pos s = 1
      · -- site `1`: fewer than `2 D - 1` earlier departures
        right; right
        have hlt : dep s 1 + 1 < 2 * D := by
          have hne : ¬ (dep s 1 + 1 = 2 * D) := fun h => ht s hs ⟨hp1, h⟩
          by_contra hc
          obtain ⟨s', hs', hp', hd'⟩ := dep_step_exists s 1 (2 * D - 1) (by omega)
          exact ht s' (by omega) ⟨hp', by omega⟩
        refine ⟨hx1, ?_⟩
        rw [hp1] at hf
        rcases hf with hf | hf <;> omega
      by_cases hl : -1 ≤ lev D s
      · right; right; exact ⟨hx1, hl⟩
      · -- a level `≤ -2` from a site `≥ 2`: count the arrivals
        push Not at hl
        have hS : ∀ s', s' < s → pos (s' + 1) = pos s → lev D s' ∈
            insert (2 * (D : ℤ) - pos s) (Finset.Icc (-1) (2 * (D : ℤ) - 2 - pos s)) := by
          intro s' hs' hy
          obtain ⟨-, hc⟩ := hAC s' hs'
          rw [hy] at hc
          rw [Finset.mem_insert, Finset.mem_Icc]
          omega
        have hc1 := arr_le_card D s (pos s) _ hS
        have hc2 := Finset.card_insert_le (2 * (D : ℤ) - pos s)
          (Finset.Icc (-1) (2 * (D : ℤ) - 2 - pos s))
        rw [Int.card_Icc] at hc2
        rcases hf with hf | hf
        · -- down move
          by_cases hy : pos s ≤ D + 1
          · by_cases hk : dep s (pos s) + 1 = D
            · right; left
              have hpD : pos s = D + 1 := by omega
              refine ⟨hpD, ?_⟩
              rw [hpD] at hk; exact hk
            · exfalso
              omega
          · exfalso
            have hS' : ∀ s', s' < s → pos (s' + 1) = pos s → lev D s' ∈
                Finset.Icc (-1) (2 * (D : ℤ) - 2 - pos s) := by
              intro s' hs' hy'
              obtain ⟨-, hc⟩ := hAC s' hs'
              rw [hy'] at hc
              rw [Finset.mem_Icc]
              omega
            have hc3 := arr_le_card D s (pos s) _ hS'
            rw [Int.card_Icc] at hc3
            omega
        · exfalso
          omega

/-- Before site `1` makes its `2 D`-th departure, every position (up to and including time
`t`) is at most `2 D - 2`. -/
theorem posO_bound (hD : 3 ≤ D) {t : ℕ} (ht : NoRecO D t) : ∀ s, s ≤ t → pos s + 2 ≤ 2 * D := by
  intro s hs
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h; rw [pos_zero]; omega
  · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact (arrival_casesO hD s' (goodO_of_noRec hD t ht s' (by omega)) (ht s' (by omega))).1

end OeisA358338
