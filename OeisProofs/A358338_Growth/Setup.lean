import OeisProofs.A358338_Observations.Obs

/-!
# A358338: the state of the walk at an even record

Fix `D ≥ 3` and the even record value `2 D - 2`.  `AtRec D T` says that at time `T` the walk is
at `1` and is about to make its `(2 D - 1)`-th departure from `1` (which lands on `2 D - 2`),
and that no earlier departure from `1` was the `(2 D - 1)`-th one.

At that moment every arrival level of site `1` has been used, so every site `x ∈ [1, D - 1]`
has made at least `x + 1` departures, `D` has made `D - 1`, and `0` has made `D`.
-/

namespace OeisA358338

open Classical

/-- At time `T` the walk is at `1`, about to make its `(2 D - 1)`-th departure from `1`. -/
def AtRec (D T : ℕ) : Prop := 3 ≤ D ∧ pos T = 1 ∧ dep T 1 + 2 = 2 * D ∧ NoRec D T

variable {D T : ℕ}

theorem AtRec.good (h : AtRec D T) : ∀ s, s < T → Good D (fun _ _ => True) s :=
  good_of_noRec h.1 (layersT D) T h.2.2.2

theorem AtRec.ac (h : AtRec D T) (s : ℕ) (hs : s < T) :
    pos (s + 1) + 3 ≤ 2 * D ∧
    ((pos s = 0 ∧ lev D s = 2 * (D : ℤ) - pos (s + 1) ∧ pos (s + 1) ≤ D ∧ 1 ≤ pos (s + 1)) ∨
     (pos (s + 1) = 1 ∧ lev D s = 0) ∨
     (1 ≤ pos s ∧ 1 ≤ lev D s ∧ lev D s + 2 + pos (s + 1) ≤ 2 * (D : ℤ) ∧
       True ∧
       ((2 * (pos (s + 1) : ℤ) - 1) ≡ 2 * (2 * pos s - 1) [ZMOD (4 * D - 3 - 2 * lev D s)] ∨
        (2 * (pos (s + 1) : ℤ) - 1) ≡ -(2 * (2 * pos s - 1))
          [ZMOD (4 * D - 3 - 2 * lev D s)]))) :=
  arrival_cases (Bad := fun _ _ => True) h.1 s (h.good s hs)

theorem AtRec.pos_lt (h : AtRec D T) : ∀ s, s ≤ T → pos s + 3 ≤ 2 * D :=
  posE_bound h.1 h.2.2.2

/-- Arrivals before `T` landing on `y`. -/
def arrSet (T y : ℕ) : Finset ℕ := (Finset.range T).filter fun s => pos (s + 1) = y

theorem card_arrSet (T y : ℕ) : (arrSet T y).card = arr T y := rfl

theorem lev_injOn (T y : ℕ) : Set.InjOn (lev D) (arrSet T y : Set ℕ) := by
  intro s hs s' hs' he
  simp only [arrSet, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs hs'
  exact lev_inj D s s' (by rw [hs.2, hs'.2]) he

theorem card_image_lev (T y : ℕ) : ((arrSet T y).image (lev D)).card = arr T y :=
  Finset.card_image_of_injOn (lev_injOn T y)

theorem arr_eq_dep (h : AtRec D T) (y : ℕ) (hy0 : y ≠ 0) (hy1 : y ≠ 1) : arr T y = dep T y := by
  have := arr_add T y
  rw [dep_succ, h.2.1] at this
  simp only [hy0, ↓reduceIte, add_zero] at this
  rw [if_neg (Ne.symm hy1)] at this
  omega

theorem arr_one (h : AtRec D T) : arr T 1 = 2 * D - 1 := by
  have := arr_add T 1
  rw [dep_succ, h.2.1] at this
  simp at this
  have := h.2.2.1
  omega

/-- Every arrival level of site `1` has been used by time `T`. -/
theorem one_full (h : AtRec D T) (l : ℤ) (hl : l ∈ insert (2 * (D : ℤ) - 1) (Finset.Icc 0 (2 * (D : ℤ) - 3))) :
    ∃ s, s < T ∧ pos (s + 1) = 1 ∧ lev D s = l := by
  have hsub : (arrSet T 1).image (lev D) ⊆ insert (2 * (D : ℤ) - 1) (Finset.Icc 0 (2 * (D : ℤ) - 3)) := by
    intro l' hl'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hl'
    simp only [arrSet, Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨-, hc⟩ := h.ac s hs.1
    rw [hs.2] at hc
    rw [Finset.mem_insert, Finset.mem_Icc]
    push_cast at hc
    have hD := h.1
    rcases hc with ⟨-, h1, -, -⟩ | ⟨-, h1⟩ | ⟨-, h1, h2, -⟩ <;> omega
  have hc1 := card_image_lev (D := D) T 1
  rw [arr_one h] at hc1
  have hc2 := Finset.card_insert_le (2 * (D : ℤ) - 1) (Finset.Icc 0 (2 * (D : ℤ) - 3))
  rw [Int.card_Icc] at hc2
  have heq := Finset.eq_of_subset_of_card_le hsub (by have := h.1; omega)
  rw [← heq] at hl
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hl
  simp only [arrSet, Finset.mem_filter, Finset.mem_range] at hs
  exact ⟨s, hs.1, hs.2, rfl⟩

/-- Every site `x ∈ [1, D - 1]` has made its `(x + 1)`-th departure. -/
theorem dep_ge_succ (h : AtRec D T) (x : ℕ) (hx1 : 1 ≤ x) (hx : x + 1 ≤ D) : x + 1 ≤ dep T x := by
  have hD := h.1
  obtain ⟨s, hs, hp, hl⟩ := one_full h (2 * (D : ℤ) - 1 - 2 * x) (by
    rw [Finset.mem_insert, Finset.mem_Icc]; right; constructor <;> omega)
  have hf := step_facts D s
  have hx' : pos s = x ∧ dep s x = x := by
    rcases hf with hf | hf
    · exfalso; rw [hp] at hf; omega
    · rw [hp] at hf
      have : pos s = x := by omega
      exact ⟨this, by rw [← this]; omega⟩
  have := dep_lt hs
  rw [hx'.1, hx'.2] at this
  omega

/-- Site `D` has made its `(D - 1)`-th departure. -/
theorem dep_D_ge (h : AtRec D T) : D - 1 ≤ dep T D := by
  have hD := h.1
  obtain ⟨s, hs, hp, hl⟩ := one_full h 0 (by
    rw [Finset.mem_insert, Finset.mem_Icc]; right; constructor <;> omega)
  have hf := step_facts D s
  have hx' : pos s = D ∧ dep s D + 2 = D := by
    rcases hf with hf | hf
    · rw [hp] at hf
      have : pos s = D := by omega
      exact ⟨this, by rw [← this]; omega⟩
    · exfalso; rw [hp] at hf; omega
  have := dep_lt hs
  rw [hx'.1] at this
  omega

/-- Site `0` has made all its `D` departures. -/
theorem dep_zero_ge (h : AtRec D T) : D ≤ dep T 0 := by
  have hsub : (Finset.Icc 1 (D - 1)).image (fun x : ℕ => 2 * (D : ℤ) - 1 - 2 * x) ⊆
      (arrSet T 0).image (lev D) := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hl
    rw [Finset.mem_Icc] at hx
    have hd := dep_ge_succ h x hx.1 (by omega)
    obtain ⟨s, hs, hps, hds⟩ := dep_step_exists T x (x - 1) (by omega)
    rw [Finset.mem_image]
    refine ⟨s, ?_, ?_⟩
    · simp only [arrSet, Finset.mem_filter, Finset.mem_range]
      refine ⟨hs, ?_⟩
      rw [pos_succ, hps, hds]; omega
    · unfold lev lvl
      rw [hps, hds, if_pos ⟨hx.1, by omega⟩]
      push_cast
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
  have h1 := Finset.card_le_card hsub
  rw [card_image_lev, Finset.card_image_of_injective _ (fun a b he => by
    have he' : 2 * (D : ℤ) - 1 - 2 * (a : ℤ) = 2 * (D : ℤ) - 1 - 2 * (b : ℤ) := he
    omega), Nat.card_Icc] at h1
  have := arr_add T 0
  simp only [↓reduceIte] at this
  rw [dep_succ, h.2.1] at this
  simp at this
  omega

theorem dep_le_cap' (h : AtRec D T) (x : ℕ) (hx : x < 2 * D - 2) : dep T x ≤ cap D x := by
  have := site_bound h.1 (layersT D) h.2.2.2 x hx
  omega

theorem dep_one (h : AtRec D T) : dep T 1 = cap D 1 := by
  have h1 := h.2.2.1
  have h2 := h.1
  have e : cap D 1 = 2 * D - 2 := by
    unfold cap
    rw [if_neg (by omega), if_pos (by omega)]
    omega
  omega

end OeisA358338
