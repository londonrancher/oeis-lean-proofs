import OeisProofs.Fold_A399658_A401747.Equality
import OeisProofs.A399658.SiteLog

/-!
# Unused exits of an A401747 cell

Statement due to Alper Ferudun (revised proofs file, end of "RELATION WITH A401747");
machine-checked here.

At the `n`-th return, the number of unused exits of the A401747 cell `z ≥ 0` is the smaller of
the numbers of unused exits of the A399658 sites `z + 1` and `-z` at the `n`-th return
(`cell_deficit_eq_min`).  Consequently, for `n ≥ 2` every A401747 cell has at most
`⌊log₂ (n - 1)⌋` unused exits (`cell_deficit_log_pred`), sharpening
`OeisA401747.site_deficit_log` by one.
-/

namespace OeisFold

/-- For `I ∈ [i + 1, n]`: `I` is A401747-bad at level `i` iff `I` or `2 n + 1 - I` is
A399658-bad at level `i`. -/
theorem bad401_iff (n i : ℕ) (hi : i < n) (I : ℤ) (h1 : (i : ℤ) + 1 ≤ I) (h2 : I ≤ n) :
    OeisA401747.Bad n i I ↔
      OeisA399658.Bad n i I ∨ OeisA399658.Bad n i (2 * (n : ℤ) + 1 - I) := by
  constructor
  · exact unfold_bad n
  · rintro (hb | hb)
    · have hf := fold_bad n i hi I h1 (by omega) hb
      have e : fold n I = I := by unfold fold; split_ifs; rfl
      rwa [e] at hf
    · have hf := fold_bad n i hi _ (by omega) (by omega) hb
      have e : fold n (2 * (n : ℤ) + 1 - I) = I := by unfold fold; split_ifs <;> omega
      rwa [e] at hf

/-- **Cell deficits** (Ferudun).  The A401747 cell `z ≥ 0` has as many unused exits as the
smaller of the A399658 sites `z + 1` and `-z`. -/
theorem cell_deficit_eq_min (n T T' : ℕ) (hn : 1 ≤ n) (h : OeisA399658.a n = some T)
    (h' : OeisA401747.a n = some T') (z : ℤ) (hz : 0 ≤ z) :
    OeisA401747.cap n z - (OeisA401747.dep T' z : ℤ) =
      min (OeisA399658.cap n (z + 1) - (OeisA399658.dep T (z + 1) : ℤ))
        (OeisA399658.cap n (-z) - (OeisA399658.dep T (-z) : ℤ)) := by
  obtain ⟨-, hd, -⟩ := OeisA399658.a_spec h
  obtain ⟨-, hd', -⟩ := OeisA401747.a_spec h'
  have c0 : OeisA401747.cap n z = (n : ℤ) - z := rfl
  have c1 : OeisA399658.cap n (z + 1) = (n : ℤ) - z := by
    unfold OeisA399658.cap; split_ifs <;> omega
  have c2 : OeisA399658.cap n (-z) = (n : ℤ) - z := by
    unfold OeisA399658.cap; split_ifs <;> omega
  have b0 := OeisA401747.dep_le_cap n T' z hd'.le
  have b1 := OeisA399658.dep_le_cap n T (z + 1) hd.le
  have b2 := OeisA399658.dep_le_cap n T (-z) hd.le
  rw [c0] at b0 ⊢
  rw [c1] at b1 ⊢
  rw [c2] at b2 ⊢
  set D := OeisA401747.dep T' z
  set D1 := OeisA399658.dep T (z + 1)
  set D2 := OeisA399658.dep T (-z)
  by_cases hc : (n : ℤ) - z ≤ 0
  · have : (D : ℤ) = 0 := by omega
    have : (D1 : ℤ) = 0 := by omega
    have : (D2 : ℤ) = 0 := by omega
    omega
  -- for every level `i` below the common cap: unused in A401747 iff unused at both sites
  have key : ∀ i : ℕ, (i : ℤ) < (n : ℤ) - z →
      ((i : ℤ) < (n : ℤ) - z - D ↔ ((i : ℤ) < (n : ℤ) - z - D1 ∧ (i : ℤ) < (n : ℤ) - z - D2)) := by
    intro i hi
    have hin : i < n := by omega
    have u0 := OeisA401747.used_iff_bad hn h' z i (by rw [c0]; exact hi)
    have u1 := OeisA399658.used_iff_bad hn h (z + 1) i (by rw [c1]; exact hi)
    have u2 := OeisA399658.used_iff_bad hn h (-z) i (by rw [c2]; exact hi)
    rw [c0] at u0
    rw [c1, show (n : ℤ) + 1 - (z + 1) = (n : ℤ) - z by ring] at u1
    rw [c2, show (n : ℤ) + 1 - -z = 2 * (n : ℤ) + 1 - ((n : ℤ) - z) by ring] at u2
    have hb := bad401_iff n i hin ((n : ℤ) - z) (by omega) (by omega)
    constructor
    · intro h0
      have n0 : ¬ OeisA401747.Bad n i ((n : ℤ) - z) := fun hb' => by
        have := u0.2 hb'; omega
      rw [hb] at n0
      push Not at n0
      constructor
      · by_contra h3; exact n0.1 (u1.1 (by omega))
      · by_contra h3; exact n0.2 (u2.1 (by omega))
    · rintro ⟨h3, h4⟩
      by_contra h5
      have := hb.1 (u0.1 (by omega))
      rcases this with h6 | h6
      · have := u1.2 h6; omega
      · have := u2.2 h6; omega
  -- conclude `d = min d1 d2`
  rcases lt_trichotomy ((n : ℤ) - z - D) (min ((n : ℤ) - z - D1) ((n : ℤ) - z - D2)) with
    hlt | heq | hgt
  · exfalso
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = (n : ℤ) - z - D := ⟨((n : ℤ) - z - D).toNat, by omega⟩
    have := (key i (by rw [hi]; omega)).2 ⟨by rw [hi]; omega, by rw [hi]; omega⟩
    omega
  · exact heq
  · exfalso
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = min ((n : ℤ) - z - D1) ((n : ℤ) - z - D2) :=
      ⟨(min ((n : ℤ) - z - D1) ((n : ℤ) - z - D2)).toNat, by omega⟩
    have := (key i (by rw [hi]; omega)).1 (by rw [hi]; omega)
    omega

/-- **Per-cell bound for A401747.**  For `n ≥ 2`, at the `n`-th return every cell `z ≥ 0` has
at most `⌊log₂ (n - 1)⌋` unused exits. -/
theorem cell_deficit_log_pred (n T' : ℕ) (hn : 2 ≤ n) (h' : OeisA401747.a n = some T')
    (z : ℤ) (hz : 0 ≤ z) :
    OeisA401747.cap n z - (OeisA401747.dep T' z : ℤ) ≤ (Nat.log 2 (n - 1) : ℤ) := by
  obtain ⟨T, h⟩ := OeisA399658.a_isSome n
  rw [cell_deficit_eq_min n T T' (by omega) h h' z hz]
  exact le_trans (min_le_left _ _) (OeisA399658.site_deficit_log_pred n T hn h (z + 1))

end OeisFold

#print axioms OeisFold.cell_deficit_eq_min
#print axioms OeisFold.cell_deficit_log_pred
