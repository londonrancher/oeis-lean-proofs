import OeisProofs.A399658.Exact
import OeisProofs.A401747.Used

/-!
# The converse fold

`unfold_bad`: if `I` is bad at level `i` for A401747, then `I` or its mirror `2 n + 1 - I` is
bad at level `i` for A399658.
-/

namespace OeisFold

theorem unfold_bad (n : ℕ) {i : ℕ} {I : ℤ} (h : OeisA401747.Bad n i I) :
    OeisA399658.Bad n i I ∨ OeisA399658.Bad n i (2 * (n : ℤ) + 1 - I) := by
  induction h with
  | root =>
    right
    rw [show 2 * (n : ℤ) + 1 - n = n + 1 by ring]
    exact OeisA399658.bad_origin n
  | @up i I _ h1 h2 ih =>
    rcases ih with hb | hb
    · exact Or.inl (OeisA399658.bad_mono_succ n i _ hb h1 (by omega))
    · exact Or.inr (OeisA399658.bad_mono_succ n i _ hb (by omega) (by omega))
  | @step i I _ ih =>
    -- `lvl - i ≡ 2 (I - i)` or `lvl - i ≡ -2 (I - i)`; the mirror negates `· - i`.
    have hm : ∀ R : ℤ, (2 * (n : ℤ) + 1 - R) - i ≡ -(R - i) [ZMOD (2 * (n : ℤ) + 1 - 2 * i)] := by
      intro R
      rw [Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩
    have hl : OeisA401747.lvl n i I - i ≡ 2 * (I - i) [ZMOD (2 * (n : ℤ) + 1 - 2 * i)] ∨
        OeisA401747.lvl n i I - i ≡ -(2 * (I - i)) [ZMOD (2 * (n : ℤ) + 1 - 2 * i)] := by
      unfold OeisA401747.lvl
      split_ifs
      · left
        rw [show 2 * I - (i : ℤ) - i = 2 * (I - i) by ring]
      · right
        rw [Int.modEq_iff_dvd]
        exact ⟨-1, by ring⟩
    rcases ih with hb | hb <;> rcases hl with hl | hl
    · exact Or.inl (OeisA399658.bad_closure n i _ _ hb hl)
    · right
      apply OeisA399658.bad_closure n i _ _ hb
      have := (hm (OeisA401747.lvl n i I)).trans (Int.ModEq.neg hl)
      rwa [neg_neg] at this
    · right
      apply OeisA399658.bad_closure n i _ _ hb
      have h3 := (hm (OeisA401747.lvl n i I)).trans (Int.ModEq.neg hl)
      have h4 := (Int.ModEq.mul_left 2 (hm I)).symm
      refine h3.trans ?_
      refine Int.ModEq.trans ?_ h4
      rw [show -(2 * (I - (i : ℤ))) = 2 * -(I - i) by ring]
    · left
      apply OeisA399658.bad_closure n i _ _ hb
      have h4 := (Int.ModEq.mul_left 2 (hm I)).symm
      refine hl.trans ?_
      refine Int.ModEq.trans ?_ h4
      rw [show -(2 * (I - (i : ℤ))) = 2 * -(I - i) by ring]

end OeisFold

#print axioms OeisFold.unfold_bad
