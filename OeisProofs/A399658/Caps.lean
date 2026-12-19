import OeisProofs.A399658.Defs

namespace OeisA399658

theorem ri_toNat_injOn (n t : ℕ) (x : ℤ) (h : Within n t) :
    Set.InjOn (fun s => (ri n s).toNat)
      (((Finset.range t).filter fun s => pos (s + 1) = x : Finset ℕ) : Set ℕ) := by
  intro s hs s' hs' he
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs hs'
  have h1 := h s hs.1
  have h2 := h s' hs'.1
  apply ri_inj n s s' (by rw [hs.2, hs'.2])
  simp only at he
  omega

theorem ri_toNat_mapsTo (n t : ℕ) (x : ℤ) (h : Within n t) :
    ∀ s ∈ (Finset.range t).filter (fun s => pos (s + 1) = x),
      (ri n s).toNat ∈ Finset.range (cap n x).toNat := by
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_range] at hs
  have h1 := h s hs.1
  have h2 := ri_range n s h1
  rw [hs.2] at h2
  simp only [Finset.mem_range]
  omega

theorem arr_le (n t : ℕ) (x : ℤ) (h : Within n t) : (arr t x : ℤ) ≤ max (cap n x) 0 := by
  have hc := Finset.card_le_card_of_injOn (fun s => (ri n s).toNat)
    (ri_toNat_mapsTo n t x h) (ri_toNat_injOn n t x h)
  rw [Finset.card_range] at hc
  unfold arr
  omega

theorem arr_surj (n t : ℕ) (x : ℤ) (h : Within n t) (heq : (arr t x : ℤ) = cap n x)
    (i : ℤ) (h0 : 0 ≤ i) (hi : i < cap n x) : ∃ s, s < t ∧ pos (s + 1) = x ∧ ri n s = i := by
  set S := (Finset.range t).filter (fun s => pos (s + 1) = x) with hS
  have hsub : S.image (fun s => (ri n s).toNat) ⊆ Finset.range (cap n x).toNat := by
    intro k hk
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
    exact ri_toNat_mapsTo n t x h s hs
  have hcard : (S.image (fun s => (ri n s).toNat)).card = S.card :=
    Finset.card_image_of_injOn (ri_toNat_injOn n t x h)
  have hSc : S.card = (cap n x).toNat := by
    have : arr t x = S.card := rfl
    omega
  have himg := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hSc, Finset.card_range])
  have hmem : i.toNat ∈ S.image (fun s => (ri n s).toNat) := by
    rw [himg, Finset.mem_range]; omega
  obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 hmem
  rw [hS] at hs
  simp only [Finset.mem_filter, Finset.mem_range] at hs
  have := h s hs.1
  exact ⟨s, hs.1, hs.2, by omega⟩

theorem within_of_dep_zero (n t : ℕ) (h : dep t 0 ≤ n) : Within n t := by
  induction t with
  | zero => intro s hs; omega
  | succ t ih =>
    have hm := dep_mono (show t ≤ t + 1 by omega) 0
    have hW := ih (by omega)
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h1 | rfl
    · exact hW s h1
    · unfold ri
      by_cases hp : pos s = 0
      · have := dep_succ s 0
        simp only [hp, ↓reduceIte] at this
        rw [hp]
        unfold cap
        simp only [lt_self_iff_false, ↓reduceIte]
        omega
      · have h1 := dep_succ s (pos s)
        simp only [↓reduceIte] at h1
        have h2 := arr_add s (pos s)
        simp only [hp, ↓reduceIte] at h2
        have h3 := arr_le n s (pos s) hW
        omega

theorem dep_le_cap (n t : ℕ) (x : ℤ) (h : dep t 0 ≤ n) : (dep t x : ℤ) ≤ max (cap n x) 0 := by
  have hW := within_of_dep_zero n t h
  by_cases hx : x = 0
  · subst hx
    unfold cap
    simp only [lt_self_iff_false, ↓reduceIte]
    omega
  · have h1 := dep_mono (show t ≤ t + 1 by omega) x
    have h2 := arr_add t x
    simp only [hx, ↓reduceIte] at h2
    have h3 := arr_le n t x hW
    omega

theorem cap_max_succ (n : ℕ) (x : ℤ) (hx : x ∈ Finset.Icc (-(n : ℤ)) n) :
    max (cap (n + 1) x) 0 = max (cap n x) 0 + 1 := by
  rw [Finset.mem_Icc] at hx
  unfold cap
  push_cast
  split_ifs <;> omega

theorem sum_cap (n : ℕ) :
    ∑ x ∈ Finset.Icc (-(n : ℤ)) n, max (cap n x) 0 = (n : ℤ) * (n + 1) := by
  induction n with
  | zero => simp [cap]
  | succ n ih =>
    have hI : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n : ℤ) + 1)) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) n)) := by
      ext y
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [hI, Finset.sum_insert, Finset.sum_insert, Finset.sum_congr rfl (cap_max_succ n),
      Finset.sum_add_distrib, ih]
    · simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
      have e1 : cap (n + 1) (-((n : ℤ) + 1)) = 0 := by unfold cap; push_cast; split_ifs <;> omega
      have e2 : cap (n + 1) ((n : ℤ) + 1) = 1 := by unfold cap; push_cast; split_ifs <;> omega
      rw [e1, e2]
      have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
      rw [this, max_self, max_eq_left (by norm_num : (0 : ℤ) ≤ 1)]
      push_cast
      ring
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

theorem sum_dep (n t : ℕ) (h : dep t 0 ≤ n) :
    ∑ x ∈ Finset.Icc (-(n : ℤ)) n, dep t x = t := by
  have hmem : ∀ s ∈ Finset.range t, pos s ∈ Finset.Icc (-(n : ℤ)) n := by
    intro s hs
    rw [Finset.mem_range] at hs
    have h1 := dep_mono (show s + 1 ≤ t by omega) (pos s)
    have h2 := dep_succ s (pos s)
    simp only [↓reduceIte] at h2
    have h3 := dep_le_cap n t (pos s) h
    rw [Finset.mem_Icc]
    have h4 : 1 ≤ cap n (pos s) := by omega
    unfold cap at h4
    split_ifs at h4 <;> omega
  have := Finset.card_eq_sum_card_fiberwise hmem
  rw [Finset.card_range] at this
  rw [Finset.sum_congr rfl (fun x _ => dep_eq_card t x)]
  exact this.symm

theorem dep_zero_gt (n : ℕ) : n < dep (n * (n + 1) + 1) 0 := by
  by_contra hc
  have hc : dep (n * (n + 1) + 1) 0 ≤ n := by omega
  have h1 := sum_dep n _ hc
  have h2 : ∑ x ∈ Finset.Icc (-(n : ℤ)) n, (dep (n * (n + 1) + 1) x : ℤ) ≤
      ∑ x ∈ Finset.Icc (-(n : ℤ)) n, max (cap n x) 0 :=
    Finset.sum_le_sum (fun x _ => dep_le_cap n _ x hc)
  rw [sum_cap, ← Nat.cast_sum, h1] at h2
  push_cast at h2
  omega

theorem filter_zero_length (t : ℕ) :
    ((List.range t).filter (fun s => (state s).position == 0)).length = dep t 0 := by
  induction t with
  | zero => simp [dep_zero]
  | succ t ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, dep_succ]
    congr 1
    by_cases hp : pos t = 0
    · have : (state t).position = 0 := hp
      simp [hp, this]
    · have : ¬ (state t).position = 0 := hp
      simp [hp, this]

theorem zeroTimes_length (b : ℕ) : (zeroTimes b).length = dep (b + 1) 0 :=
  filter_zero_length (b + 1)

theorem a_isSome (n : ℕ) : ∃ t, a n = some t := by
  have h : n < (zeroTimes (n * (n + 1))).length := by
    rw [zeroTimes_length]; exact dep_zero_gt n
  exact ⟨_, List.getElem?_eq_getElem h⟩

theorem filter_range_getElem? (p : ℕ → Bool) (m k t : ℕ)
    (h : ((List.range m).filter p)[k]? = some t) :
    ((List.range t).filter p).length = k := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    rw [List.range_succ, List.filter_append] at h
    by_cases hk : k < ((List.range m).filter p).length
    · rw [List.getElem?_append_left hk] at h
      exact ih h
    · rw [List.getElem?_append_right (by omega)] at h
      by_cases hp : p m = true
      · simp only [List.filter_cons, hp, ↓reduceIte, List.filter_nil] at h
        rw [List.getElem?_singleton] at h
        split_ifs at h with h0
        · simp only [Option.some.injEq] at h
          subst h
          omega
      · simp [hp] at h

theorem a_spec {n t : ℕ} (h : a n = some t) : pos t = 0 ∧ dep t 0 = n ∧ t ≤ n * (n + 1) := by
  unfold a zeroTimes at h
  have hm := List.mem_of_getElem? h
  rw [List.mem_filter, List.mem_range] at hm
  have hl := filter_range_getElem? _ _ _ _ h
  rw [filter_zero_length] at hl
  refine ⟨?_, hl, by omega⟩
  have := hm.2
  simpa [pos] using this

theorem a_mono {n n' t t' : ℕ} (h : a n = some t) (h' : a n' = some t') (hn : n' ≤ n) :
    t' ≤ t := by
  obtain ⟨hp, hd, -⟩ := a_spec h
  obtain ⟨hp', hd', -⟩ := a_spec h'
  by_contra hc
  have := dep_lt (show t < t' by omega)
  rw [hp] at this
  omega

end OeisA399658
