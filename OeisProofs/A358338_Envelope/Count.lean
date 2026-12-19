import OeisProofs.A358338_Envelope.Layer

/-!
# Counting the slots: an upper bound on the time of the record

Under `NoRec D t`, every departure is good, so each site `x` can only have made the
departures whose levels are `≥ 1` (plus the special level-`0` one of the site `D`), and only
those whose levels `l` have `Bad l x`.  Summing over the sites bounds `t`.
-/

namespace OeisA358338

open Classical

/-- The number of departures a site can make before the record. -/
def cap (D x : ℕ) : ℕ :=
  if x = 0 then D else if x < D then 2 * D - 1 - x else if x = D then D - 1 else 2 * D - 2 - x

variable {D : ℕ} {Bad : ℤ → ℕ → Prop}

theorem pos_bound (hD : 3 ≤ D) (hL : Layers D Bad) {t : ℕ} (ht : NoRec D t) :
    ∀ s, s < t → pos s + 3 ≤ 2 * D := by
  intro s hs
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h; rw [pos_zero]; omega
  · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact (arrival_cases (Bad := Bad) hD s' (good_of_noRec hD hL t ht s' (by omega))).1

theorem dep_zero_le (hD : 3 ≤ D) (hL : Layers D Bad) {t : ℕ} (ht : NoRec D t) :
    dep t 0 ≤ D := by
  by_contra h
  obtain ⟨s, hs, hp, hd⟩ := dep_step_exists t 0 D (by omega)
  rcases good_of_noRec hD hL t ht s hs with ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega

theorem dep_D_le (hD : 3 ≤ D) (hL : Layers D Bad) {t : ℕ} (ht : NoRec D t) :
    dep t D ≤ D - 1 := by
  by_contra h
  obtain ⟨s, hs, hp, hd⟩ := dep_step_exists t D (D - 1) (by omega)
  rcases good_of_noRec hD hL t ht s hs with ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨-, h1, -⟩
  · omega
  · omega
  · unfold lev lvl at h1
    rw [hp, hd] at h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)] at h1
    omega

theorem dep_last (hD : 3 ≤ D) (hL : Layers D Bad) {t : ℕ} (ht : NoRec D t) (x : ℕ)
    (hx1 : 1 ≤ x) (hxD : x ≠ D) (hk : 1 ≤ dep t x) :
    1 ≤ lvl D x (dep t x) ∧ Bad (lvl D x (dep t x)) x := by
  obtain ⟨s, hs, hp, hd⟩ := dep_step_exists t x (dep t x - 1) (by omega)
  have hlev : lev D s = lvl D x (dep t x) := by
    unfold lev; rw [hp, hd]; congr 1; omega
  rcases good_of_noRec hD hL t ht s hs with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1, h2⟩
  · omega
  · omega
  · rw [hlev, hp] at h2; rw [hlev] at h1
    exact ⟨h1, h2⟩

theorem lvl_cap (x k ℓ : ℕ) (hx1 : 1 ≤ x) (hxD : x ≠ D) (hx : x + 3 ≤ 2 * D) (_hk : 1 ≤ k)
    (h : (ℓ : ℤ) + 1 ≤ lvl D x k) : k + ℓ ≤ cap D x := by
  unfold lvl at h
  unfold cap
  split_ifs at h ⊢ <;> omega

theorem site_bound (hD : 3 ≤ D) (hL : Layers D Bad) {t : ℕ} (ht : NoRec D t) (x : ℕ)
    (hx : x < 2 * D - 2) :
    dep t x + (if 1 ≤ x ∧ ¬ Bad 1 x then 1 else 0) +
      (if 1 ≤ x ∧ x ≤ 2 * D - 4 ∧ ¬ Bad 2 x then 1 else 0) ≤ cap D x := by
  by_cases hx0 : x = 0
  · subst hx0
    have := dep_zero_le hD hL ht
    simp [cap, this]
  by_cases hxD : x = D
  · subst hxD
    have := dep_D_le hD hL ht
    have b1 : Bad 1 x := hL.root 1 x le_rfl (by omega) (by omega) (Or.inr ⟨le_rfl, by omega⟩)
    have b2 : Bad 2 x := hL.root 2 x (by norm_num) (by omega) (by omega) (Or.inr ⟨le_rfl, by omega⟩)
    simp only [b1, b2, not_true_eq_false, and_false, ite_false, cap]
    split_ifs <;> omega
  have hx1 : 1 ≤ x := by omega
  have hx3 : x + 3 ≤ 2 * D := by omega
  by_cases hk : dep t x = 0
  · rw [hk]
    unfold cap
    split_ifs <;> omega
  obtain ⟨hl1, hb⟩ := dep_last hD hL ht x hx1 hxD (by omega)
  have c0 := lvl_cap (D := D) x (dep t x) 0 hx1 hxD hx3 (by omega) (by simpa using hl1)
  by_cases hb2 : Bad 2 x
  · by_cases hb1 : Bad 1 x
    · simp only [hb1, hb2, not_true_eq_false, and_false, ite_false]; omega
    · have : (1 : ℤ) + 1 ≤ lvl D x (dep t x) := by
        by_contra hc
        exact hb1 (hL.le' x hx1 hx3 _ 1 hl1 (by omega) hb)
      have c1 := lvl_cap (D := D) x (dep t x) 1 hx1 hxD hx3 (by omega) (by simpa using this)
      simp only [hb2, not_true_eq_false, and_false, ite_false]
      split_ifs <;> omega
  · have : (2 : ℤ) + 1 ≤ lvl D x (dep t x) := by
      by_contra hc
      exact hb2 (hL.le' x hx1 hx3 _ 2 hl1 (by omega) hb)
    have c2 := lvl_cap (D := D) x (dep t x) 2 hx1 hxD hx3 (by omega) (by simpa using this)
    split_ifs <;> omega

/-- **Record bound.**  If site `1` has not yet made its `(2 D - 1)`-th departure before time
`t`, then `t` plus the numbers of sites that are not bad at levels `1` and `2` is at most
`∑ cap`. -/
theorem record_bound (hD : 3 ≤ D) (hL : Layers D Bad) {t : ℕ} (ht : NoRec D t) :
    t + ((Finset.Icc 1 (2 * D - 3)).filter (fun x => ¬ Bad 1 x)).card +
      ((Finset.Icc 1 (2 * D - 4)).filter (fun x => ¬ Bad 2 x)).card ≤
      ∑ x ∈ Finset.range (2 * D - 2), cap D x := by
  have hsum := sum_dep t (2 * D - 2) (fun s hs => by
    have := pos_bound hD hL ht s hs; omega)
  have e1 : ((Finset.Icc 1 (2 * D - 3)).filter (fun x => ¬ Bad 1 x)).card =
      ∑ x ∈ Finset.range (2 * D - 2), (if 1 ≤ x ∧ ¬ Bad 1 x then 1 else 0) := by
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h1, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, by omega⟩, h3⟩
  have e2 : ((Finset.Icc 1 (2 * D - 4)).filter (fun x => ¬ Bad 2 x)).card =
      ∑ x ∈ Finset.range (2 * D - 2),
        (if 1 ≤ x ∧ x ≤ 2 * D - 4 ∧ ¬ Bad 2 x then 1 else 0) := by
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h1, h2, h3⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h2, h3⟩, h4⟩
  rw [e1, e2, ← hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  rw [Finset.mem_range] at hx
  exact site_bound hD hL ht x hx

/-- The record happens: site `1` makes its `(2 D - 1)`-th departure, which lands on
`2 D - 2`. -/
theorem record_exists (hD : 3 ≤ D) (hL : Layers D Bad) (T : ℕ)
    (hT : ∑ x ∈ Finset.range (2 * D - 2), cap D x <
      T + ((Finset.Icc 1 (2 * D - 3)).filter (fun x => ¬ Bad 1 x)).card +
        ((Finset.Icc 1 (2 * D - 4)).filter (fun x => ¬ Bad 2 x)).card) :
    ∃ s, s < T ∧ pos (s + 1) = 2 * D - 2 := by
  by_contra hno
  have ht : NoRec D T := by
    intro s hs ⟨h1, h2⟩
    apply hno
    refine ⟨s, hs, ?_⟩
    rw [pos_succ, h1]
    omega
  have := record_bound hD hL ht
  omega

end OeisA358338
