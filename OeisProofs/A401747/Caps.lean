import OeisProofs.A401747.Defs

/-!
# Caps for A401747: existence of `a n` and `a n ≤ n (n + 1) / 2`
-/

namespace OeisA401747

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
    omega
  · have h1 := dep_mono (show t ≤ t + 1 by omega) x
    have h2 := arr_add t x
    simp only [hx, ↓reduceIte] at h2
    have h3 := arr_le n t x hW
    omega

/-- `2 ∑_{x=0}^{n} max (n - x) 0 = n (n + 1)`. -/
theorem sum_cap (n : ℕ) :
    2 * ∑ x ∈ Finset.Icc (0 : ℤ) (n : ℤ), max (cap n x) 0 = (n : ℤ) * (n + 1) := by
  induction n with
  | zero => simp [cap]
  | succ n ih =>
    have hI : Finset.Icc (0 : ℤ) ((n + 1 : ℕ) : ℤ) = insert ((n : ℤ) + 1) (Finset.Icc (0 : ℤ) (n : ℤ)) := by
      ext y
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have hc : ∀ x ∈ Finset.Icc (0 : ℤ) (n : ℤ), max (cap (n + 1) x) 0 = max (cap n x) 0 + 1 := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      unfold cap
      push_cast
      omega
    rw [hI, Finset.sum_insert (by simp), Finset.sum_congr rfl hc, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have e1 : max (cap (n + 1) ((n : ℤ) + 1)) 0 = 0 := by unfold cap; push_cast; omega
    rw [e1]
    have : ((n : ℤ) + 1 - 0).toNat = n + 1 := by omega
    rw [this]
    push_cast
    linear_combination ih

theorem sum_dep (n t : ℕ) (h : dep t 0 ≤ n) :
    ∑ x ∈ Finset.Icc (0 : ℤ) (n : ℤ), dep t x = t := by
  have hmem : ∀ s ∈ Finset.range t, pos s ∈ Finset.Icc (0 : ℤ) (n : ℤ) := by
    intro s hs
    rw [Finset.mem_range] at hs
    have h1 := dep_mono (show s + 1 ≤ t by omega) (pos s)
    have h2 := dep_succ s (pos s)
    simp only [↓reduceIte] at h2
    have h3 := dep_le_cap n t (pos s) h
    have h5 := pos_nonneg s
    rw [Finset.mem_Icc]
    unfold cap at h3
    omega
  have := Finset.card_eq_sum_card_fiberwise hmem
  rw [Finset.card_range] at this
  rw [Finset.sum_congr rfl (fun x _ => dep_eq_card t x)]
  exact this.symm

theorem dep_zero_gt (n : ℕ) : n < dep (n * (n + 1) / 2 + 1) 0 := by
  by_contra hc
  have hc : dep (n * (n + 1) / 2 + 1) 0 ≤ n := by omega
  have h1 := sum_dep n _ hc
  have h2 : ∑ x ∈ Finset.Icc (0 : ℤ) (n : ℤ), (dep (n * (n + 1) / 2 + 1) x : ℤ) ≤
      ∑ x ∈ Finset.Icc (0 : ℤ) (n : ℤ), max (cap n x) 0 :=
    Finset.sum_le_sum (fun x _ => dep_le_cap n _ x hc)
  have h3 := sum_cap n
  rw [← Nat.cast_sum, h1] at h2
  have h4 : ((n * (n + 1) : ℕ) : ℤ) = (n : ℤ) * (n + 1) := by push_cast; ring
  generalize n * (n + 1) = m at h2 h4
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
    · have : (state t).position = 0 := by unfold pos at hp; exact_mod_cast hp
      simp [hp, this]
    · have : ¬ (state t).position = 0 := by
        intro h'; apply hp; unfold pos; rw [h']; rfl
      simp [hp, this]

theorem zeroTimes_length (b : ℕ) : (zeroTimes b).length = dep (b + 1) 0 :=
  filter_zero_length (b + 1)

/-- `a n` is always defined. -/
theorem a_isSome (n : ℕ) : ∃ t, a n = some t := by
  have h : n < (zeroTimes (n * (n + 1) / 2)).length := by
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

/-- `a n = some T` means: the walk is at `0` at time `T`, it left `0` exactly `n` times
before `T`, and `T ≤ n (n + 1) / 2`. -/
theorem a_spec {n t : ℕ} (h : a n = some t) :
    pos t = 0 ∧ dep t 0 = n ∧ t ≤ n * (n + 1) / 2 := by
  unfold a zeroTimes at h
  have hm := List.mem_of_getElem? h
  rw [List.mem_filter, List.mem_range] at hm
  have hl := filter_range_getElem? _ _ _ _ h
  rw [filter_zero_length] at hl
  refine ⟨?_, hl, by omega⟩
  have := hm.2
  have h0 : (state t).position = 0 := by simpa using this
  unfold pos; rw [h0]; rfl

end OeisA401747
