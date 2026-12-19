import OeisProofs.Fold_A399658_A401747.Fold

/-!
# `A399658 (n) ≤ 2 · A401747 (n)`

By `return_time_exact`, `a399658 n = ∑_{i<n} |badSet n i|`.  The fold maps each half of
`badSet n i` injectively into `S n i`, the A401747-bad points of level `i`; and the pairs
`(i, I)` with `I ∈ S n i` are distinct used exits of the A401747 walk at its `n`-th return,
so `∑_{i<n} |S n i| ≤ a401747 n`.
-/

namespace OeisFold

open scoped Classical in
/-- Points `I ∈ [i + 1, n]` bad at level `i` for A401747. -/
noncomputable def S (n i : ℕ) : Finset ℤ :=
  (Finset.Icc (0 : ℤ) n).filter fun I => (i : ℤ) + 1 ≤ I ∧ OeisA401747.Bad n i I

open scoped Classical in
theorem mem_S (n i : ℕ) (I : ℤ) :
    I ∈ S n i ↔ (0 ≤ I ∧ I ≤ n) ∧ (i : ℤ) + 1 ≤ I ∧ OeisA401747.Bad n i I := by
  unfold S
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem card_badSet_le_two (n i : ℕ) (hi : i < n) :
    (OeisA399658.badSet n i).card ≤ 2 * (S n i).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := OeisA399658.badSet n i)
    (fun R => R ≤ (n : ℤ))
  have hA : ((OeisA399658.badSet n i).filter (fun R => R ≤ (n : ℤ))).card ≤ (S n i).card := by
    apply Finset.card_le_card_of_injOn (fun R => R)
    · intro R hR
      have hR' : R ∈ (OeisA399658.badSet n i).filter (fun R => R ≤ (n : ℤ)) := hR
      rw [Finset.mem_filter, OeisA399658.mem_badSet] at hR'
      obtain ⟨⟨⟨h1, h2⟩, hb⟩, hle⟩ := hR'
      have hf := fold_bad n i hi R h1 h2 hb
      have e : fold n R = R := by unfold fold; split_ifs; rfl
      rw [e] at hf
      show R ∈ S n i
      rw [mem_S]
      exact ⟨⟨by omega, hle⟩, h1, hf⟩
    · intro R _ R' _ he
      exact he
  have hB : ((OeisA399658.badSet n i).filter (fun R => ¬ R ≤ (n : ℤ))).card ≤ (S n i).card := by
    apply Finset.card_le_card_of_injOn (fun R => 2 * (n : ℤ) + 1 - R)
    · intro R hR
      have hR' : R ∈ (OeisA399658.badSet n i).filter (fun R => ¬ R ≤ (n : ℤ)) := hR
      rw [Finset.mem_filter, OeisA399658.mem_badSet] at hR'
      obtain ⟨⟨⟨h1, h2⟩, hb⟩, hle⟩ := hR'
      have hf := fold_bad n i hi R h1 h2 hb
      have e : fold n R = 2 * (n : ℤ) + 1 - R := by unfold fold; split_ifs; rfl
      rw [e] at hf
      show 2 * (n : ℤ) + 1 - R ∈ S n i
      rw [mem_S]
      exact ⟨⟨by omega, by omega⟩, by omega, hf⟩
    · intro R _ R' _ he
      simp only at he
      omega
  omega

open scoped Classical in
/-- At each site, the levels at which the budget coordinate is bad are distinct used exits. -/
theorem card_levels_le_dep (n T : ℕ) (hn : 1 ≤ n) (hT : OeisA401747.pos T = 0)
    (hd : OeisA401747.dep T 0 = n) (I : ℤ) (hI0 : 0 ≤ I) :
    ((Finset.range n).filter fun i : ℕ => (i : ℤ) + 1 ≤ I ∧ OeisA401747.Bad n i I).card ≤
      OeisA401747.dep T ((n : ℤ) - I) := by
  classical
  set D := OeisA401747.dep T ((n : ℤ) - I) with hD
  have hsub : ((Finset.range n).filter fun i : ℕ => (i : ℤ) + 1 ≤ I ∧ OeisA401747.Bad n i I) ⊆
      Finset.Ico (I.toNat - D) I.toNat := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨-, h1, hb⟩ := hi
    obtain ⟨-, u2, u3⟩ := OeisA401747.used_of_bad hn hT hd hb
    unfold OeisA401747.cap at u2 u3
    rw [Finset.mem_Ico]
    rw [← hD] at u3
    omega
  have := Finset.card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

/-- `∑_{i<n} |S n i| ≤ a401747 n`. -/
theorem sum_S_le (n T : ℕ) (h : OeisA401747.a n = some T) :
    ∑ i ∈ Finset.range n, (S n i).card ≤ T := by
  classical
  obtain ⟨hT, hd, -⟩ := OeisA401747.a_spec h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have e1 : ∑ i ∈ Finset.range n, (S n i).card =
      ∑ I ∈ Finset.Icc (0 : ℤ) n,
        ((Finset.range n).filter fun i : ℕ => (i : ℤ) + 1 ≤ I ∧ OeisA401747.Bad n i I).card := by
    simp only [Finset.card_filter]
    unfold S
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have e2 : ∑ I ∈ Finset.Icc (0 : ℤ) n, OeisA401747.dep T ((n : ℤ) - I) =
      ∑ x ∈ Finset.Icc (0 : ℤ) n, OeisA401747.dep T x := by
    apply Finset.sum_nbij' (fun I => (n : ℤ) - I) (fun x => (n : ℤ) - x)
    · intro I hI
      simp only [Finset.mem_Icc] at hI ⊢
      omega
    · intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      omega
    · intro I _; ring
    · intro x _; ring
    · intro I _; rfl
  have e3 := OeisA401747.sum_dep n T hd.le
  have hle : ∑ I ∈ Finset.Icc (0 : ℤ) n,
      ((Finset.range n).filter fun i : ℕ => (i : ℤ) + 1 ≤ I ∧ OeisA401747.Bad n i I).card ≤
      ∑ I ∈ Finset.Icc (0 : ℤ) n, OeisA401747.dep T ((n : ℤ) - I) := by
    apply Finset.sum_le_sum
    intro I hI
    rw [Finset.mem_Icc] at hI
    exact card_levels_le_dep n T hn hT hd I hI.1
  omega

/-- **Main theorem.** `A399658 (n) ≤ 2 · A401747 (n)`. -/
theorem a399658_le_two_mul_a401747 (n T T' : ℕ) (h : OeisA399658.a n = some T)
    (h' : OeisA401747.a n = some T') : T ≤ 2 * T' := by
  rw [OeisA399658.return_time_exact n T h]
  have h1 : ∑ i ∈ Finset.range n, (OeisA399658.badSet n i).card ≤
      ∑ i ∈ Finset.range n, 2 * (S n i).card :=
    Finset.sum_le_sum fun i hi => card_badSet_le_two n i (Finset.mem_range.1 hi)
  rw [← Finset.mul_sum] at h1
  have h2 := sum_S_le n T' h'
  omega

end OeisFold

#print axioms OeisFold.fold_bad
#print axioms OeisFold.a399658_le_two_mul_a401747
