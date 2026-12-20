import OeisProofs.Fold_A399658_A401747.Compare

/-!
# Exactness for A401747: `a401747 n = ∑_{i<n} |S n i|`

`A401747/Used.lean` proves *bad ⇒ used* (`used_of_bad`).  Here we prove the converse counting
direction, the analogue of `OeisA399658.bad_ri` / `dep_le_card_bad`: every jump made before
the `n`-th return leaves a site whose budget coordinate `I = n - x` is bad (in the A401747 sense)
at the level of the jump's reverse index (`bad_ri`).  Hence `dep T x` is at most the number of
bad levels of `n - x`, and with `used_of_bad` it is exactly that number (`dep_eq_card_bad`,
`used_iff_bad`).  Summing over sites gives `a401747 n = ∑_{i<n} |S n i|`
(`OeisFold.a401747_exact`).  The layer theorem for A401747 is stated in Alper Ferudun's
proofs file ("RELATION WITH A401747").
-/

namespace OeisA401747

theorem pos_succ_land (n s : ℕ) : pos (s + 1) = land n (pos s) (ri n s) := by
  unfold land
  exact pos_succ_ri n s

/-- Pigeonhole: some earlier arrival at `pos s ≠ 0` used a reverse index no larger than the
one used when leaving at time `s`. -/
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

/-- Monotonicity in the level, inside `[k + 1, n]`. -/
theorem bad_mono {n i k : ℕ} {I : ℤ} (h : Bad n i I) (hik : i ≤ k) (h1 : (k : ℤ) + 1 ≤ I)
    (h2 : I ≤ n) : Bad n k I := by
  induction k, hik using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    push_cast at h1
    exact Bad.up (ih (by omega)) (by omega) h2

/-- Every jump before a time at which the root has been left at most `n` times leaves a site
whose budget coordinate is bad at the level of the jump's reverse index. -/
theorem bad_ri (n T : ℕ) (hT : dep T 0 ≤ n) :
    ∀ s, s < T → Bad n (ri n s).toNat ((n : ℤ) - pos s) := by
  have hW := within_of_dep_zero n T hT
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    have h0 := hW s hs
    have hri : ri n s = cap n (pos s) - 1 - (dep s (pos s) : ℤ) := rfl
    have hp0 := pos_nonneg s
    by_cases hz : pos s = 0
    · rw [hz] at hri ⊢
      unfold cap at hri
      rw [sub_zero]
      exact bad_root n _ (by omega)
    · obtain ⟨s', hs', hp, hle⟩ := exists_arrival_le n s (fun u hu => hW u (by omega)) hz
      have h0' := hW s' (by omega)
      have ih' := ih s' hs' (by omega)
      have hstep := Bad.step ih'
      have e : lvl n (ri n s').toNat ((n : ℤ) - pos s') = (n : ℤ) - pos s := by
        have := lvl_eq_land n (ri n s').toNat ((n : ℤ) - pos s')
        rw [show (n : ℤ) - ((n : ℤ) - pos s') = pos s' by ring,
          Int.toNat_of_nonneg h0', ← pos_succ_land, hp] at this
        omega
      rw [e] at hstep
      unfold cap at hri
      exact bad_mono hstep (by omega) (by omega) (by omega)

open scoped Classical in
/-- The departures from `x` have distinct reverse indices, all bad for `n - x`. -/
theorem dep_le_card_bad (n T : ℕ) (x : ℤ) (hT : dep T 0 ≤ n) :
    dep T x ≤
      ((Finset.range (cap n x).toNat).filter fun i => Bad n i ((n : ℤ) - x)).card := by
  have hW := within_of_dep_zero n T hT
  rw [dep_eq_card]
  apply Finset.card_le_card_of_injOn (fun s => (ri n s).toNat)
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs
    obtain ⟨hs, rfl⟩ := hs
    have h0 := hW s hs
    have hri : ri n s = cap n (pos s) - 1 - (dep s (pos s) : ℤ) := rfl
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨by omega, bad_ri n T hT s hs⟩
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
/-- At the `n`-th return, the bad levels of `n - x` are exactly the used reverse indices
`[cap - dep, cap)`. -/
theorem badLevels_eq {n T : ℕ} (hn : 1 ≤ n) (h : a n = some T) (x : ℤ) :
    ((Finset.range (cap n x).toNat).filter fun i => Bad n i ((n : ℤ) - x)) =
      Finset.Ico ((cap n x).toNat - dep T x) (cap n x).toNat := by
  obtain ⟨hT, hd, -⟩ := a_spec h
  have hcap := dep_le_cap n T x hd.le
  have hsub : ((Finset.range (cap n x).toNat).filter fun i => Bad n i ((n : ℤ) - x)) ⊆
      Finset.Ico ((cap n x).toNat - dep T x) (cap n x).toNat := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨-, u2, u3⟩ := used_of_bad hn hT hd hi.2
    rw [show (n : ℤ) - ((n : ℤ) - x) = x by ring] at u2 u3
    rw [Finset.mem_Ico]
    omega
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Nat.card_Ico]
  have := dep_le_card_bad n T x hd.le
  omega

/-- **Exactness for A401747.**  At the `n`-th return, the exit with reverse index `i` of the
site `x` has been used iff `n - x` is bad at level `i`. -/
theorem used_iff_bad {n T : ℕ} (hn : 1 ≤ n) (h : a n = some T) (x : ℤ) (i : ℕ)
    (hi : (i : ℤ) < cap n x) :
    cap n x - i ≤ dep T x ↔ Bad n i ((n : ℤ) - x) := by
  have he := badLevels_eq hn h x
  have hmem := congrArg (fun S => i ∈ S) he
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, eq_iff_iff] at hmem
  obtain ⟨-, hd, -⟩ := a_spec h
  have hcap := dep_le_cap n T x hd.le
  constructor
  · intro hu
    exact (hmem.2 ⟨by omega, by omega⟩).2
  · intro hb
    have := hmem.1 ⟨by omega, hb⟩
    omega

end OeisA401747

namespace OeisFold

/-- `a401747 n ≤ ∑_{i<n} |S n i|`. -/
theorem sum_S_ge (n T : ℕ) (h : OeisA401747.a n = some T) :
    T ≤ ∑ i ∈ Finset.range n, (S n i).card := by
  classical
  obtain ⟨hT, hd, -⟩ := OeisA401747.a_spec h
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
  have hle : ∑ I ∈ Finset.Icc (0 : ℤ) n, OeisA401747.dep T ((n : ℤ) - I) ≤
      ∑ I ∈ Finset.Icc (0 : ℤ) n,
        ((Finset.range n).filter fun i : ℕ => (i : ℤ) + 1 ≤ I ∧ OeisA401747.Bad n i I).card := by
    apply Finset.sum_le_sum
    intro I hI
    rw [Finset.mem_Icc] at hI
    have h1 := OeisA401747.dep_le_card_bad n T ((n : ℤ) - I) hd.le
    rw [show (n : ℤ) - ((n : ℤ) - I) = I by ring] at h1
    refine le_trans h1 (Finset.card_le_card ?_)
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
    unfold OeisA401747.cap at hi
    exact ⟨by omega, by omega, hi.2⟩
  omega

/-- **Exact formula for A401747.** `a401747 n = ∑_{i<n} |S n i|`. -/
theorem a401747_exact (n T : ℕ) (h : OeisA401747.a n = some T) :
    T = ∑ i ∈ Finset.range n, (S n i).card :=
  le_antisymm (sum_S_ge n T h) (sum_S_le n T h)

end OeisFold

#print axioms OeisA401747.used_iff_bad
#print axioms OeisFold.a401747_exact
