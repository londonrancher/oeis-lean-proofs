import OeisProofs.A399658.Caps

/-!
# An upper bound family for the A399658 return time

For every `k ≤ n` and exponents `L i` with `2 ^ L i ≡ 1 (mod 2 n + 1 - 2 i)` (`i < k`),
`a n + ∑_{i<k} (2 n - 2 i) ≤ n (n + 1) + ∑_{i<k} ∏_{j≤i} L j`.
-/

namespace OeisA399658

/-! ## Bad sets -/

/-- `Bad n i R`: the mirrored coordinate `R = n + 1 - x` can be reached with exit index `i`. -/
def Bad (n : ℕ) : ℕ → ℤ → Prop
  | 0, R => ∃ j : ℕ, R ≡ 2 ^ j [ZMOD (2 * (n : ℤ) + 1)]
  | i + 1, R => ∃ (j : ℕ) (b : ℤ), (i : ℤ) + 2 ≤ b ∧ b ≤ 2 * n - i - 1 ∧ Bad n i b ∧
      R - (i + 1) ≡ 2 ^ j * (b - (i + 1)) [ZMOD (2 * (n : ℤ) + 1 - 2 * (i + 1))]

theorem bad_zero_iff (n : ℕ) (R : ℤ) :
    Bad n 0 R ↔ ∃ j : ℕ, R ≡ 2 ^ j [ZMOD (2 * (n : ℤ) + 1)] := Iff.rfl

theorem bad_succ_iff (n i : ℕ) (R : ℤ) :
    Bad n (i + 1) R ↔ ∃ (j : ℕ) (b : ℤ), (i : ℤ) + 2 ≤ b ∧ b ≤ 2 * n - i - 1 ∧ Bad n i b ∧
      R - (i + 1) ≡ 2 ^ j * (b - (i + 1)) [ZMOD (2 * (n : ℤ) + 1 - 2 * (i + 1))] := Iff.rfl

/-- The step congruence in mirrored coordinates. -/
theorem step_modEq (n s : ℕ) :
    (n : ℤ) + 1 - pos (s + 1) - ri n s ≡ 2 * ((n : ℤ) + 1 - pos s - ri n s)
      [ZMOD (2 * (n : ℤ) + 1 - 2 * ri n s)] := by
  have e := pos_succ_ri n s
  rw [Int.modEq_iff_dvd]
  split_ifs at e with hp
  · exact ⟨0, by rw [e]; ring⟩
  · exact ⟨1, by rw [e]; ring⟩

/-- Fact 1 (closure under a jump with the same exit index). -/
theorem bad_closure (n i : ℕ) (R R' : ℤ) (h : Bad n i R)
    (hc : R' - i ≡ 2 * (R - i) [ZMOD (2 * (n : ℤ) + 1 - 2 * i)]) : Bad n i R' := by
  cases i with
  | zero =>
    obtain ⟨j, hj⟩ := h
    refine ⟨j + 1, ?_⟩
    simp only [Nat.cast_zero, sub_zero, mul_zero] at hc
    have h2 : 2 * R ≡ 2 * 2 ^ j [ZMOD (2 * (n : ℤ) + 1)] := Int.ModEq.mul_left 2 hj
    rw [pow_succ']
    exact hc.trans h2
  | succ i =>
    obtain ⟨j, b, h1, h2, h3, h4⟩ := h
    refine ⟨j + 1, b, h1, h2, h3, ?_⟩
    push_cast at hc
    have h5 : 2 * (R - ((i : ℤ) + 1)) ≡ 2 * (2 ^ j * (b - ((i : ℤ) + 1)))
        [ZMOD (2 * (n : ℤ) + 1 - 2 * ((i : ℤ) + 1))] := Int.ModEq.mul_left 2 h4
    rw [pow_succ', mul_assoc]
    exact hc.trans h5

/-- Fact 2, one level. -/
theorem bad_mono_succ (n i : ℕ) (R : ℤ) (h : Bad n i R) (h1 : (i : ℤ) + 2 ≤ R)
    (h2 : R ≤ 2 * n - i - 1) : Bad n (i + 1) R :=
  ⟨0, R, h1, h2, h, by rw [pow_zero, one_mul]⟩

/-- Fact 2 (monotone in the level, as long as the site allows the exit index). -/
theorem bad_mono (n i k : ℕ) (R : ℤ) (h : Bad n i R) (hik : i ≤ k) (h1 : (k : ℤ) + 1 ≤ R)
    (h2 : R ≤ 2 * n - k) : Bad n k R := by
  induction k, hik using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    push_cast at h1 h2
    exact bad_mono_succ n m R (ih (by omega) (by omega)) (by omega) (by omega)

/-- Fact 3 (the origin is bad at level `0`). -/
theorem bad_base (n L0 : ℕ) (hL : 0 < L0) (h : (2 : ℤ) ^ L0 ≡ 1 [ZMOD (2 * (n : ℤ) + 1)]) :
    Bad n 0 ((n : ℤ) + 1) := by
  refine ⟨L0 - 1, ?_⟩
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 h
  have e : (2 : ℤ) ^ L0 = 2 * 2 ^ (L0 - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e] at hc
  rw [Int.modEq_iff_dvd]
  exact ⟨-2 ^ (L0 - 1) - (n + 1) * c, by linear_combination (-(n : ℤ) - 1) * hc⟩

/-! ## The invariant -/

/-- Pigeonhole: some earlier arrival at `pos s ≠ 0` used an exit index no larger than the one
used when leaving at time `s`. -/
theorem exists_arrival_le (n s : ℕ) (hW : Within n (s + 1)) (hz : pos s ≠ 0) :
    ∃ s', s' < s ∧ pos (s' + 1) = pos s ∧ ri n s' ≤ ri n s := by
  by_contra hcon
  push Not at hcon
  have hWs : Within n s := fun u hu => hW u (by omega)
  have h0 := hW s (by omega)
  have hri : ri n s = cap n (pos s) - 1 - (dep s (pos s) : ℤ) := rfl
  have hsucc := dep_succ s (pos s)
  simp only [↓reduceIte] at hsucc
  have harr := arr_add s (pos s)
  simp only [hz, ↓reduceIte, add_zero] at harr
  have hmaps : ∀ u ∈ (Finset.range s).filter (fun u => pos (u + 1) = pos s),
      (ri n u).toNat ∈ Finset.Ico ((ri n s).toNat + 1) (cap n (pos s)).toNat := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_range] at hu
    have h1 := hWs u hu.1
    have h2 := ri_range n u h1
    rw [hu.2] at h2
    have h3 := hcon u hu.1 hu.2
    rw [Finset.mem_Ico]
    omega
  have hc := Finset.card_le_card_of_injOn (fun u => (ri n u).toNat) hmaps
    (ri_toNat_injOn n s (pos s) hWs)
  rw [Nat.card_Ico] at hc
  have hSc : ((Finset.range s).filter (fun u => pos (u + 1) = pos s)).card = arr s (pos s) := rfl
  omega

/-- Claim J: every jump leaves a site that is bad at the level of its exit index. -/
theorem bad_ri (n T : ℕ) (hT : dep T 0 ≤ n) (hb : Bad n 0 ((n : ℤ) + 1)) :
    ∀ s, s < T → Bad n (ri n s).toNat ((n : ℤ) + 1 - pos s) := by
  have hW := within_of_dep_zero n T hT
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    have h0 := hW s hs
    have hri : ri n s = cap n (pos s) - 1 - (dep s (pos s) : ℤ) := rfl
    by_cases hz : pos s = 0
    · rw [hz] at hri ⊢
      have hcap : cap n 0 = n := by unfold cap; simp
      rw [hcap] at hri
      rw [sub_zero]
      exact bad_mono n 0 _ _ hb (Nat.zero_le _) (by omega) (by omega)
    · obtain ⟨s', hs', hp, hle⟩ := exists_arrival_le n s (fun u hu => hW u (by omega)) hz
      have h0' := hW s' (by omega)
      have ih' := ih s' hs' (by omega)
      have hstep := step_modEq n s'
      have hcast : (((ri n s').toNat : ℕ) : ℤ) = ri n s' := Int.toNat_of_nonneg h0'
      rw [← hcast, hp] at hstep
      have hb' := bad_closure n _ _ _ ih' hstep
      refine bad_mono n _ _ _ hb' (by omega) ?_ ?_
      · unfold cap at hri; split_ifs at hri <;> omega
      · unfold cap at hri; split_ifs at hri <;> omega

/-! ## Counting -/

open scoped Classical in
/-- The departures from `x` have distinct exit indices, all bad for `x`. -/
theorem dep_le_card_bad (n T : ℕ) (x : ℤ) (hT : dep T 0 ≤ n) (hb : Bad n 0 ((n : ℤ) + 1)) :
    dep T x ≤
      ((Finset.range (cap n x).toNat).filter fun i => Bad n i ((n : ℤ) + 1 - x)).card := by
  have hW := within_of_dep_zero n T hT
  rw [dep_eq_card]
  apply Finset.card_le_card_of_injOn (fun s => (ri n s).toNat)
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs
    obtain ⟨hs, rfl⟩ := hs
    have h0 := hW s hs
    have hri : ri n s = cap n (pos s) - 1 - (dep s (pos s) : ℤ) := rfl
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨by omega, bad_ri n T hT hb s hs⟩
  · intro s hs s' hs' he
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs hs'
    have h0 := hW s hs.1
    have h0' := hW s' hs'.1
    have hri : ri n s = cap n (pos s) - 1 - (dep s (pos s) : ℤ) := rfl
    have hri' : ri n s' = cap n (pos s') - 1 - (dep s' (pos s') : ℤ) := rfl
    simp only at he
    rw [hs.2] at hri
    rw [hs'.2] at hri'
    rcases lt_trichotomy s s' with hlt | heq | hgt
    · have := dep_lt hlt
      rw [hs.2] at this
      omega
    · exact heq
    · have := dep_lt hgt
      rw [hs'.2] at this
      omega

open scoped Classical in
/-- Per-site inequality: departures plus unused good exit indices below `k` fit in the cap. -/
theorem site_ineq (n T k : ℕ) (x : ℤ) (hT : dep T 0 ≤ n) (hb : Bad n 0 ((n : ℤ) + 1)) :
    (dep T x : ℤ) + (((Finset.range k).filter
      fun i : ℕ => (i : ℤ) < cap n x ∧ ¬ Bad n i ((n : ℤ) + 1 - x)).card : ℤ)
      ≤ max (cap n x) 0 := by
  have h1 := dep_le_card_bad n T x hT hb
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (cap n x).toNat)
    (fun i => Bad n i ((n : ℤ) + 1 - x))
  have h3 : ((Finset.range k).filter
      fun i : ℕ => (i : ℤ) < cap n x ∧ ¬ Bad n i ((n : ℤ) + 1 - x)).card ≤
      ((Finset.range (cap n x).toNat).filter fun i => ¬ Bad n i ((n : ℤ) + 1 - x)).card := by
    apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    rw [Finset.mem_range]
    exact ⟨by omega, hi.2.2⟩
  rw [Finset.card_range] at h2
  omega

theorem sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ a ∈ s, (t.filter (fun b => P a b)).card = ∑ b ∈ t, (s.filter (fun a => P a b)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-! ## Counting the bad coordinates -/

open scoped Classical in
/-- The bad mirrored coordinates at level `i` among those that allow exit index `i`. -/
noncomputable def badSet (n i : ℕ) : Finset ℤ :=
  (Finset.Icc ((i : ℤ) + 1) (2 * n - i)).filter fun R => Bad n i R

open scoped Classical in
theorem mem_badSet (n i : ℕ) (R : ℤ) :
    R ∈ badSet n i ↔ ((i : ℤ) + 1 ≤ R ∧ R ≤ 2 * n - i) ∧ Bad n i R := by
  unfold badSet
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem pow_two_mod_period (m : ℤ) (L : ℕ) (h : (2 : ℤ) ^ L ≡ 1 [ZMOD m]) (j : ℕ) :
    (2 : ℤ) ^ j ≡ 2 ^ (j % L) [ZMOD m] := by
  have e : (2 : ℤ) ^ j = (2 ^ L) ^ (j / L) * 2 ^ (j % L) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h2 := (h.pow (j / L)).mul_right (2 ^ (j % L))
  rw [one_pow, one_mul, ← e] at h2
  exact h2

theorem card_badSet_zero (n L0 : ℕ) (hL : 0 < L0)
    (h : (2 : ℤ) ^ L0 ≡ 1 [ZMOD (2 * (n : ℤ) + 1)]) : (badSet n 0).card ≤ L0 := by
  have hsub : badSet n 0 ⊆
      (Finset.range L0).image (fun j : ℕ => (2 : ℤ) ^ j % (2 * (n : ℤ) + 1)) := by
    intro R hR
    rw [mem_badSet] at hR
    obtain ⟨⟨h1, h2⟩, j, hj⟩ := hR
    push_cast at h1 h2
    rw [Finset.mem_image]
    refine ⟨j % L0, Finset.mem_range.2 (Nat.mod_lt _ hL), ?_⟩
    have h3 := hj.trans (pow_two_mod_period _ L0 h j)
    have h4 : R % (2 * (n : ℤ) + 1) = R := Int.emod_eq_of_lt (by omega) (by omega)
    rw [← h4]
    exact h3.symm
  calc (badSet n 0).card
      ≤ ((Finset.range L0).image (fun j : ℕ => (2 : ℤ) ^ j % (2 * (n : ℤ) + 1))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range L0).card := Finset.card_image_le
    _ = L0 := Finset.card_range L0

theorem card_badSet_succ (n i Ls : ℕ) (hi : i + 1 ≤ n) (hL : 0 < Ls)
    (h : (2 : ℤ) ^ Ls ≡ 1 [ZMOD (2 * (n : ℤ) + 1 - 2 * ((i : ℤ) + 1))]) :
    (badSet n (i + 1)).card ≤ (badSet n i).card * Ls := by
  have hsub : badSet n (i + 1) ⊆ ((badSet n i) ×ˢ (Finset.range Ls)).image
      (fun p : ℤ × ℕ => ((i : ℤ) + 1) +
        (2 ^ p.2 * (p.1 - ((i : ℤ) + 1))) % (2 * (n : ℤ) + 1 - 2 * ((i : ℤ) + 1))) := by
    intro R hR
    rw [mem_badSet] at hR
    obtain ⟨⟨h1, h2⟩, j, b, hb1, hb2, hb3, hj⟩ := hR
    push_cast at h1 h2
    rw [Finset.mem_image]
    refine ⟨(b, j % Ls), ?_, ?_⟩
    · rw [Finset.mem_product, mem_badSet]
      exact ⟨⟨⟨by omega, by omega⟩, hb3⟩, Finset.mem_range.2 (Nat.mod_lt _ hL)⟩
    · have h3 := hj.trans ((pow_two_mod_period _ Ls h j).mul_right (b - ((i : ℤ) + 1)))
      have h4 : (R - ((i : ℤ) + 1)) % (2 * (n : ℤ) + 1 - 2 * ((i : ℤ) + 1))
          = R - ((i : ℤ) + 1) := Int.emod_eq_of_lt (by omega) (by have := hi; omega)
      have h5 : (2 ^ (j % Ls) * (b - ((i : ℤ) + 1))) % (2 * (n : ℤ) + 1 - 2 * ((i : ℤ) + 1))
          = R - ((i : ℤ) + 1) := by
        rw [← h4]
        exact h3.symm
      show (i : ℤ) + 1 + (2 ^ (j % Ls) * (b - ((i : ℤ) + 1))) %
        (2 * (n : ℤ) + 1 - 2 * ((i : ℤ) + 1)) = R
      rw [h5]
      ring
  calc (badSet n (i + 1)).card
      ≤ (((badSet n i) ×ˢ (Finset.range Ls)).image
          (fun p : ℤ × ℕ => ((i : ℤ) + 1) +
            (2 ^ p.2 * (p.1 - ((i : ℤ) + 1))) % (2 * (n : ℤ) + 1 - 2 * ((i : ℤ) + 1)))).card :=
        Finset.card_le_card hsub
    _ ≤ ((badSet n i) ×ˢ (Finset.range Ls)).card := Finset.card_image_le
    _ = (badSet n i).card * Ls := by rw [Finset.card_product, Finset.card_range]

theorem card_badSet (n k : ℕ) (L : ℕ → ℕ) (hk : k ≤ n)
    (hL : ∀ i, i < k → 0 < L i ∧ (2 : ℤ) ^ (L i) ≡ 1 [ZMOD (2 * (n : ℤ) + 1 - 2 * i)]) :
    ∀ i, i < k → (badSet n i).card ≤ ∏ j ∈ Finset.range (i + 1), L j := by
  intro i
  induction i with
  | zero =>
    intro hi
    obtain ⟨h1, h2⟩ := hL 0 hi
    simp only [Nat.cast_zero, mul_zero, sub_zero] at h2
    rw [Finset.prod_range_one]
    exact card_badSet_zero n (L 0) h1 h2
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := hL (i + 1) hi
    push_cast at h2
    rw [Finset.prod_range_succ]
    exact le_trans (card_badSet_succ n i (L (i + 1)) (by omega) h1 h2)
      (Nat.mul_le_mul_right _ (ih (by omega)))

open scoped Classical in
/-- Among the `2 n - 2 i` sites allowing exit index `i`, all but `badSet n i` are good. -/
theorem card_good_ge (n i : ℕ) (hi : i ≤ n) :
    (2 * (n : ℤ) - 2 * i) ≤ (((Finset.Icc (-(n : ℤ)) n).filter
      fun x => (i : ℤ) < cap n x ∧ ¬ Bad n i ((n : ℤ) + 1 - x)).card : ℤ)
        + (badSet n i).card := by
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc ((i : ℤ) + 1) (2 * n - i)) (fun R => Bad n i R)
  rw [Int.card_Icc] at h2
  have h3 : ((Finset.Icc ((i : ℤ) + 1) (2 * n - i)).filter fun R => ¬ Bad n i R).card ≤
      ((Finset.Icc (-(n : ℤ)) n).filter
        fun x => (i : ℤ) < cap n x ∧ ¬ Bad n i ((n : ℤ) + 1 - x)).card := by
    apply Finset.card_le_card_of_injOn (fun R => (n : ℤ) + 1 - R)
    · intro R hR
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hR ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hR
      refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
      · unfold cap; split_ifs <;> omega
      · rwa [show (n : ℤ) + 1 - (n + 1 - R) = R by ring]
    · intro R _ R' _ he
      simp only at he
      omega
  have h4 : (badSet n i).card =
      ((Finset.Icc ((i : ℤ) + 1) (2 * n - i)).filter fun R => Bad n i R).card := rfl
  omega

/-! ## The bound -/

open scoped Classical in
theorem upper_core (n k t : ℕ) (L : ℕ → ℕ) (hk : k ≤ n)
    (hL : ∀ i, i < k → 0 < L i ∧ (2 : ℤ) ^ (L i) ≡ 1 [ZMOD (2 * (n : ℤ) + 1 - 2 * i)])
    (h : a n = some t) :
    (t : ℤ) + ∑ i ∈ Finset.range k, (2 * (n : ℤ) - 2 * i)
      ≤ (n : ℤ) * (n + 1) + ∑ i ∈ Finset.range k, ∏ j ∈ Finset.range (i + 1), (L j : ℤ) := by
  obtain ⟨-, hd, hle⟩ := a_spec h
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact_mod_cast hle
  have hT : dep t 0 ≤ n := hd.le
  have hb : Bad n 0 ((n : ℤ) + 1) := by
    obtain ⟨h1, h2⟩ := hL 0 hk0
    simp only [Nat.cast_zero, mul_zero, sub_zero] at h2
    exact bad_base n (L 0) h1 h2
  have hB := Finset.sum_le_sum (s := Finset.Icc (-(n : ℤ)) n)
    (fun x _ => site_ineq n t k x hT hb)
  rw [Finset.sum_add_distrib, sum_cap, ← Nat.cast_sum, sum_dep n t hT, ← Nat.cast_sum,
    sum_card_filter_comm, Nat.cast_sum] at hB
  have hD : ∀ i ∈ Finset.range k, (2 * (n : ℤ) - 2 * i) ≤
      (((Finset.Icc (-(n : ℤ)) n).filter
        fun x => (i : ℤ) < cap n x ∧ ¬ Bad n i ((n : ℤ) + 1 - x)).card : ℤ)
        + ∏ j ∈ Finset.range (i + 1), (L j : ℤ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 := card_good_ge n i (by omega)
    have h2 := card_badSet n k L hk hL i hi
    have h3 : ((badSet n i).card : ℤ) ≤ ∏ j ∈ Finset.range (i + 1), (L j : ℤ) := by
      exact_mod_cast h2
    linarith
  have hE := Finset.sum_le_sum hD
  rw [Finset.sum_add_distrib] at hE
  linarith

/-- **Upper bound family.** For `k ≤ n` and exponents `L i` (`i < k`) with
`2 ^ L i ≡ 1 (mod 2 n + 1 - 2 i)`, the `n`-th return time `t` satisfies
`t + ∑_{i<k} (2 n - 2 i) ≤ n (n + 1) + ∑_{i<k} ∏_{j≤i} L j`. -/
theorem return_time_upper_bound (n k t : ℕ) (L : ℕ → ℕ) (hk : k ≤ n)
    (hL : ∀ i, i < k → 0 < L i ∧ (2 : ℤ) ^ (L i) ≡ 1 [ZMOD (2 * (n : ℤ) + 1 - 2 * i)])
    (h : a n = some t) :
    (t : ℤ) + ∑ i ∈ Finset.range k, (2 * (n : ℤ) - 2 * i)
      ≤ (n : ℤ) * (n + 1) + ∑ i ∈ Finset.range k, ∏ j ∈ Finset.range (i + 1), (L j : ℤ) :=
  upper_core n k t L hk hL h

/-- The case `n = 2 ^ e`, `k = 2`, `L 0 = 2 e + 2`, `L 1 = e + 1`. -/
theorem return_time_pow_two (e t : ℕ) (he : 1 ≤ e) (h : a (2 ^ e) = some t) :
    t + 3 * 2 ^ e ≤ (2 ^ e) ^ 2 + 2 * e ^ 2 + 6 * e + 6 := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hL : ∀ i, i < 2 → 0 < (fun i : ℕ => if i = 0 then 2 * e + 2 else e + 1) i ∧
      (2 : ℤ) ^ ((fun i : ℕ => if i = 0 then 2 * e + 2 else e + 1) i) ≡ 1
        [ZMOD (2 * ((2 ^ e : ℕ) : ℤ) + 1 - 2 * i)] := by
    intro i hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · refine ⟨by simp, ?_⟩
      simp only [↓reduceIte, Nat.cast_zero, mul_zero, sub_zero]
      rw [Int.modEq_iff_dvd]
      push_cast
      exact ⟨1 - 2 * 2 ^ e, by ring⟩
    · refine ⟨by simp, ?_⟩
      simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one]
      rw [Int.modEq_iff_dvd]
      push_cast
      exact ⟨-1, by ring⟩
  have hmain := return_time_upper_bound (2 ^ e) 2 t
    (fun i => if i = 0 then 2 * e + 2 else e + 1) hk hL h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, zero_add, one_mul, ↓reduceIte, one_ne_zero, Nat.cast_zero,
    Nat.cast_one, mul_zero, mul_one, sub_zero] at hmain
  push_cast at hmain
  have key : (t : ℤ) + 3 * 2 ^ e ≤ (2 ^ e) ^ 2 + 2 * (e : ℤ) ^ 2 + 6 * e + 6 := by
    linarith
  exact_mod_cast key

/-- A criterion for `a n < n ^ 2 - 5 n`: small multiplicative orders of `2` modulo
`2 n + 1`, `2 n - 1`, `2 n - 3`, `2 n - 5`. -/
theorem below_conjecture_of_small_orders (n t : ℕ) (L : ℕ → ℕ) (hn : 4 ≤ n)
    (hL : ∀ i, i < 4 → 0 < L i ∧ (2 : ℤ) ^ (L i) ≡ 1 [ZMOD (2 * (n : ℤ) + 1 - 2 * i)])
    (hs : L 0 * (1 + L 1 * (1 + L 2 * (1 + L 3))) + 12 < 2 * n)
    (h : a n = some t) : t + 5 * n < n ^ 2 := by
  have hmain := return_time_upper_bound n 4 t L hn hL h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, zero_add, one_mul, Nat.cast_zero, Nat.cast_one, mul_zero,
    mul_one, sub_zero] at hmain
  push_cast at hmain
  have hs' : (L 0 : ℤ) * (1 + L 1 * (1 + L 2 * (1 + L 3))) + 12 < 2 * n := by
    exact_mod_cast hs
  have key : (t : ℤ) + 5 * n < (n : ℤ) ^ 2 := by
    linarith
  exact_mod_cast key

end OeisA399658

#print axioms OeisA399658.return_time_upper_bound
#print axioms OeisA399658.return_time_pow_two
#print axioms OeisA399658.below_conjecture_of_small_orders
