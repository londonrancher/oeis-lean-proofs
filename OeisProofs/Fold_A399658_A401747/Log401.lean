import OeisProofs.Fold_A399658_A401747.Cell
import OeisProofs.A399658.Zeros

/-!
# A logarithmic lower bound for A401747 (Ferudun's Section 8 bound)

Statement and paper proof communicated by the author, Alper Ferudun (Dec 2026); machine-checked
here.  For `n ≥ 1`, `A401747 (n) ≥ n (n + 1) / 2 - (n / 2) log₂ n`.

Proof: by `a401747_exact`, the deficit `n (n + 1) / 2 - a n` counts the pairs `(i, I)` with
`i + 1 ≤ I ≤ n` and `I` not A401747-bad at level `i`.  By `bad401_iff`, such an `I` is not
A399658-bad at level `i`, so by Ferudun's binary-zeros lemma `I - i - 1` has more than `i` binary
zeros.  Hence the deficit is at most `Zs n = ∑_{s < n} nz s`, and `2 ^ (2 Zs N) ≤ N ^ N`.
-/

namespace OeisFold

open OeisA399658 (nz Zs Zs_succ Zs_double nz_even nz_odd nz_zero zeros_of_good)

open scoped Classical in
theorem good401_card_le (n i : ℕ) (hi : i < n) :
    n - i ≤ (S n i).card + ((Finset.range n).filter fun s => i + 1 ≤ nz s).card := by
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc ((i : ℤ) + 1) n) (fun I => OeisA401747.Bad n i I)
  rw [Int.card_Icc] at h2
  have hA : ((Finset.Icc ((i : ℤ) + 1) n).filter fun I => OeisA401747.Bad n i I).card ≤
      (S n i).card := by
    apply Finset.card_le_card
    intro I hI
    rw [Finset.mem_filter, Finset.mem_Icc] at hI
    rw [mem_S]
    refine ⟨⟨by omega, hI.1.2⟩, hI.1.1, hI.2⟩
  have hB : ((Finset.Icc ((i : ℤ) + 1) n).filter fun I => ¬ OeisA401747.Bad n i I).card ≤
      ((Finset.range n).filter fun s => i + 1 ≤ nz s).card := by
    apply Finset.card_le_card_of_injOn (fun I : ℤ => (I - i - 1).toNat)
    · intro I hI
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hI
      obtain ⟨⟨h1, h2⟩, h3⟩ := hI
      have hnb : ¬ OeisA399658.Bad n i I := fun hb =>
        h3 ((bad401_iff n i hi I h1 h2).2 (Or.inl hb))
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨by omega, ?_⟩
      have hz := zeros_of_good n _ (I - i).toNat i le_rfl (by omega) (by omega) hi
        (by rwa [Int.toNat_of_nonneg (by omega), sub_add_cancel])
      have e : (I - i).toNat - 1 = (I - i - 1).toNat := by omega
      rwa [e] at hz
    · intro I hI I' hI' he
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hI hI'
      simp only at he
      omega
  omega

theorem sum_sub_range (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (n - i) = n * (n + 1) := by
  have h := OeisA399658.sum_full n n le_rfl
  have e : ∑ i ∈ Finset.range n, (2 * n - 2 * i) = 2 * ∑ i ∈ Finset.range n, (n - i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by omega
  rw [e] at h
  have : n * (n + 1) = n * n + n := by ring
  have : 2 * n * n = n * n + n * n := by ring
  omega

open scoped Classical in
/-- **Deficit bound for A401747.** `n (n + 1) ≤ 2 a n + 2 ∑_{s < n} nz s`. -/
theorem deficit401_le_zeros (n T : ℕ) (h : OeisA401747.a n = some T) :
    n * (n + 1) ≤ 2 * T + 2 * Zs n := by
  have hT := a401747_exact n T h
  have hpt : ∀ i ∈ Finset.range n, n - i ≤
      (S n i).card + ((Finset.range n).filter fun s => i + 1 ≤ nz s).card :=
    fun i hi => good401_card_le n i (Finset.mem_range.1 hi)
  have h1 := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← hT, OeisA399658.sum_card_filter_comm] at h1
  have h2 : ∑ s ∈ Finset.range n, ((Finset.range n).filter fun i => i + 1 ≤ nz s).card
      ≤ Zs n := by
    apply Finset.sum_le_sum
    intro s _
    calc ((Finset.range n).filter fun i => i + 1 ≤ nz s).card
        ≤ (Finset.range (nz s)).card := Finset.card_le_card (fun i hi => by
          rw [Finset.mem_filter] at hi
          exact Finset.mem_range.2 (by omega))
      _ = nz s := Finset.card_range _
  have h3 := sum_sub_range n
  omega

theorem Zs_odd (m : ℕ) (hm : 1 ≤ m) : Zs (2 * m + 1) = Zs m + Zs (m + 1) + m := by
  have h1 := Zs_double m hm
  rw [Zs_succ, nz_even m (by omega), Zs_succ]
  omega

/-- `2 ^ (2 Zs N) ≤ N ^ N` for `N ≥ 1`, i.e. `∑_{s < N} nz s ≤ (N / 2) log₂ N`. -/
theorem Zs_pow_bound : ∀ N : ℕ, 1 ≤ N → 2 ^ (2 * Zs N) ≤ N ^ N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
    · have hm : 1 ≤ m := by omega
      have hd := Zs_double m hm
      have hIH := ih m (by omega) hm
      generalize Zs m = f at hd hIH
      have e1 : 2 ^ (2 * Zs (2 * m)) * 2 ^ 2 = (2 ^ (2 * f)) ^ 2 * 2 ^ (2 * m) := by
        rw [← pow_add, ← pow_mul, ← pow_add]; congr 1; omega
      have e2 : (2 * m) ^ (2 * m) = (m ^ m) ^ 2 * 2 ^ (2 * m) := by
        rw [mul_pow, ← pow_mul, mul_comm m 2]; ring
      have key : 2 ^ (2 * Zs (2 * m)) * 2 ^ 2 ≤ (2 * m) ^ (2 * m) * 2 ^ 2 := by
        rw [e1, e2]
        calc (2 ^ (2 * f)) ^ 2 * 2 ^ (2 * m) ≤ (m ^ m) ^ 2 * 2 ^ (2 * m) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hIH 2)
          _ ≤ (m ^ m) ^ 2 * 2 ^ (2 * m) * 2 ^ 2 := Nat.le_mul_of_pos_right _ (by norm_num)
      exact Nat.le_of_mul_le_mul_right key (by norm_num)
    · rcases (show m = 0 ∨ 1 ≤ m by omega) with rfl | hm
      · simp [Zs, nz_zero]
      have ho := Zs_odd m hm
      have hA := ih m (by omega) hm
      have hB := ih (m + 1) (by omega) (by omega)
      rw [ho]
      generalize Zs m = f at hA
      generalize Zs (m + 1) = g at hB
      have he : 2 * (f + g + m) = 2 * f + 2 * g + 2 * m := by ring
      rw [he, pow_add, pow_add]
      have hsq : (2 * m) * (2 * (m + 1)) ≤ (2 * m + 1) ^ 2 := by nlinarith
      have hlin : 2 * (m + 1) ≤ 2 * (2 * m + 1) := by omega
      have e3 : m ^ m * (m + 1) ^ (m + 1) * 2 ^ (2 * m) * 2 =
          ((2 * m) * (2 * (m + 1))) ^ m * (2 * (m + 1)) := by
        rw [mul_pow, mul_pow, mul_pow, pow_succ, show 2 * m = m + m by ring, pow_add]
        ring
      have e4 : ((2 * m + 1) ^ 2) ^ m * (2 * m + 1) = (2 * m + 1) ^ (2 * m + 1) := by
        rw [← pow_mul, pow_succ, mul_comm 2 m]
      have key : 2 ^ (2 * f) * 2 ^ (2 * g) * 2 ^ (2 * m) * 2 ≤ (2 * m + 1) ^ (2 * m + 1) * 2 := by
        calc 2 ^ (2 * f) * 2 ^ (2 * g) * 2 ^ (2 * m) * 2
            ≤ m ^ m * (m + 1) ^ (m + 1) * 2 ^ (2 * m) * 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hB))
          _ = ((2 * m) * (2 * (m + 1))) ^ m * (2 * (m + 1)) := e3
          _ ≤ ((2 * m + 1) ^ 2) ^ m * (2 * (2 * m + 1)) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hsq _) hlin
          _ = (2 * m + 1) ^ (2 * m + 1) * 2 := by rw [← e4]; ring
      exact Nat.le_of_mul_le_mul_right key (by norm_num)

/-- **Ferudun's bound for A401747.** `a n ≥ n (n + 1) / 2 - (n / 2) log₂ n` for `n ≥ 1`,
with `log₂ n = log n / log 2`. -/
theorem a401747_log2_ferudun (n T : ℕ) (hn : 1 ≤ n) (h : OeisA401747.a n = some T) :
    (n : ℝ) * (n + 1) / 2 - n / 2 * (Real.log n / Real.log 2) ≤ T := by
  have h1 := deficit401_le_zeros n T h
  have h2 := Zs_pow_bound n hn
  have hr : ((2 : ℝ) ^ (2 * Zs n)) ≤ (n : ℝ) ^ n := by exact_mod_cast h2
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hZ : (2 * (Zs n : ℝ)) ≤ n * (Real.log n / Real.log 2) := by
    rw [mul_div_assoc', le_div_iff₀ hL2]
    linarith
  have h1' : (n : ℝ) * (n + 1) ≤ 2 * T + 2 * Zs n := by exact_mod_cast h1
  nlinarith

end OeisFold

#print axioms OeisFold.good401_card_le
#print axioms OeisFold.deficit401_le_zeros
#print axioms OeisFold.Zs_pow_bound
#print axioms OeisFold.a401747_log2_ferudun
