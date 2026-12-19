import OeisProofs.A399658.Exact
import OeisProofs.A401747.Log

/-!
# The fold from A399658 bad sets to A401747 bad sets

`fold n R = R` for `R ≤ n` and `2 n + 1 - R` otherwise.  `fold_bad`: if `R ∈ [i + 1, 2 n - i]`
is bad at level `i` for A399658, then `fold n R` is bad at level `i` for A401747.
-/

namespace OeisFold

/-- `x ≡ ± y [ZMOD m]`. -/
def PM (m x y : ℤ) : Prop := x ≡ y [ZMOD m] ∨ x ≡ -y [ZMOD m]

theorem PM.symm {m x y : ℤ} (h : PM m x y) : PM m y x := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right
    have := (Int.ModEq.neg h).symm
    rwa [neg_neg] at this

theorem PM.trans {m x y z : ℤ} (h1 : PM m x y) (h2 : PM m y z) : PM m x z := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inr (h1.trans h2)
  · exact Or.inr (h1.trans (Int.ModEq.neg h2))
  · left
    have := h1.trans (Int.ModEq.neg h2)
    rwa [neg_neg] at this

theorem PM.mul_left {m x y : ℤ} (c : ℤ) (h : PM m x y) : PM m (c * x) (c * y) := by
  rcases h with h | h
  · exact Or.inl (h.mul_left c)
  · right
    have := h.mul_left c
    rwa [mul_neg] at this

theorem modEq_eq {m a b : ℤ} (h : a ≡ b [ZMOD m]) (ha0 : 0 ≤ a) (ham : a < m) (hb0 : 0 ≤ b)
    (hbm : b < m) : a = b := by
  unfold Int.ModEq at h
  rwa [Int.emod_eq_of_lt ha0 ham, Int.emod_eq_of_lt hb0 hbm] at h

/-- The level map of A401747 is a signed doubling in the coordinate `I - i`. -/
theorem lvl_pm (n i : ℕ) (K : ℤ) :
    PM (2 * (n : ℤ) + 1 - 2 * i) (OeisA401747.lvl n i K - i) (2 * (K - i)) := by
  unfold OeisA401747.lvl PM
  split_ifs
  · left
    rw [show 2 * K - (i : ℤ) - i = 2 * (K - i) by ring]
  · right
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩

theorem iter_props {n : ℕ} (i : ℕ) {I : ℤ} (hI : OeisA401747.Bad n i I) (j : ℕ) :
    OeisA401747.Bad n i ((OeisA401747.lvl n i)^[j] I) ∧
    PM (2 * (n : ℤ) + 1 - 2 * i) ((OeisA401747.lvl n i)^[j] I - i) (2 ^ j * (I - i)) := by
  induction j with
  | zero =>
    refine ⟨hI, Or.inl ?_⟩
    rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨OeisA401747.Bad.step ih.1, ?_⟩
    have h := (lvl_pm n i ((OeisA401747.lvl n i)^[j] I)).trans (ih.2.mul_left 2)
    rwa [← mul_assoc, ← pow_succ'] at h

/-- **Orbit lemma.** Every point of `[i + 1, n]` that is `± 2 ^ j` times a bad point (in the
coordinate `I - i`, modulo `2 n + 1 - 2 i`) is bad. -/
theorem orbit {n i : ℕ} (hn : 1 ≤ n) {I : ℤ} (hI : OeisA401747.Bad n i I) (j : ℕ) {I' : ℤ}
    (h1 : (i : ℤ) + 1 ≤ I') (h2 : I' ≤ n)
    (hc : PM (2 * (n : ℤ) + 1 - 2 * i) (I' - i) (2 ^ j * (I - i))) :
    OeisA401747.Bad n i I' := by
  obtain ⟨hb, hp⟩ := iter_props i hI j
  have hr := OeisA401747.bad_range hn hb
  generalize (OeisA401747.lvl n i)^[j] I = K at hb hp hr
  rcases hc.trans hp.symm with h | h
  · have := modEq_eq h (by omega) (by omega) (by omega) (by omega)
    have e : I' = K := by omega
    rw [e]
    exact hb
  · exfalso
    have h' : I' - i ≡ (2 * (n : ℤ) + 1 - 2 * i) - (K - i) [ZMOD (2 * (n : ℤ) + 1 - 2 * i)] :=
      h.trans (by rw [Int.modEq_iff_dvd]; exact ⟨1, by ring⟩)
    have := modEq_eq h' (by omega) (by omega) (by omega) (by omega)
    omega

/-- The fold of `[1, 2 n]` onto `[1, n]`. -/
def fold (n : ℕ) (R : ℤ) : ℤ := if R ≤ n then R else 2 * n + 1 - R

theorem fold_pm (n : ℕ) (R k : ℤ) : PM (2 * (n : ℤ) + 1 - 2 * k) (fold n R - k) (R - k) := by
  unfold fold PM
  split_ifs
  · exact Or.inl (Int.ModEq.refl _)
  · right
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩

theorem fold_range (n : ℕ) (k R : ℤ) (h1 : k + 1 ≤ R) (h2 : R ≤ 2 * n - k) :
    k + 1 ≤ fold n R ∧ fold n R ≤ n := by
  unfold fold
  split_ifs <;> omega

/-- **Fold lemma.** -/
theorem fold_bad (n : ℕ) : ∀ i : ℕ, i < n → ∀ R : ℤ, (i : ℤ) + 1 ≤ R → R ≤ 2 * n - i →
    OeisA399658.Bad n i R → OeisA401747.Bad n i (fold n R) := by
  intro i
  induction i with
  | zero =>
    intro hi R h1 h2 hR
    obtain ⟨j, hj⟩ := hR
    have hn : 1 ≤ n := by omega
    have hr := fold_range n 0 R (by simpa using h1) (by simpa using h2)
    apply orbit hn OeisA401747.Bad.root (j + 1) (by simpa using hr.1) hr.2
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    have p1 := fold_pm n R 0
    simp only [mul_zero, sub_zero] at p1
    have e : (2 : ℤ) ^ (j + 1) * n ≡ -(2 ^ j) [ZMOD 2 * (n : ℤ) + 1] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-2 ^ j, by ring⟩
    have p3 : PM (2 * (n : ℤ) + 1) (2 ^ j) (2 ^ (j + 1) * n) := PM.symm (Or.inr e)
    exact p1.trans (PM.trans (Or.inl hj) p3)
  | succ i ih =>
    intro hi R h1 h2 hR
    obtain ⟨j, b, hb1, hb2, hb, hc⟩ := hR
    have hn : 1 ≤ n := by omega
    have hfb := ih (by omega) b (by omega) (by omega) hb
    have hbr := fold_range n ((i : ℤ) + 1) b (by omega) (by omega)
    have hup := OeisA401747.Bad.up hfb hbr.1 hbr.2
    push_cast at h1 h2 ⊢
    have hRr := fold_range n ((i : ℤ) + 1) R h1 (by omega)
    apply orbit hn hup j (by push_cast; exact hRr.1) hRr.2
    push_cast
    have p1 := fold_pm n R ((i : ℤ) + 1)
    have p2 : PM (2 * (n : ℤ) + 1 - 2 * ((i : ℤ) + 1)) (R - ((i : ℤ) + 1))
        (2 ^ j * (b - ((i : ℤ) + 1))) := Or.inl hc
    have p3 := (fold_pm n b ((i : ℤ) + 1)).symm.mul_left (2 ^ j)
    exact p1.trans (p2.trans p3)

end OeisFold
