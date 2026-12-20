import OeisProofs.A399658.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The binary-zeros bound for the A399658 return time

Lemma and bound due to Alper Ferudun (communicated by the author, Dec 2026); machine-checked here.

With `Bad n i` as in `Upper.lean`, call `R` *good at level `i`* if `i + 1 ≤ R ≤ 2 n - i`
and `¬ Bad n i R`, and write `r = R - i`.  **Ferudun's lemma** (`zeros_of_good`): if `R` is
good at level `i`, then `r - 1` has at least `i + 1` zeros in binary.  (For even `r`, halve
it at the same level; for odd `r`, pass to level `i - 1`, where the coordinate is `r + 1`, and
halve there.  `nz s` is the number of zeros among the binary digits of `s`, `nz 0 = 0`.)

Summing over levels: `n (n + 1) ≤ a n + ∑_{s < 2 n} nz s` (`deficit_le_zeros`).  The zero
count satisfies `2 ^ (2 F(n) + 1) ≤ n ^ (2 n)` for `n ≥ 2`, where `F n = ∑_{s < 2n} nz s`
(`zeros_pow_bound`), which gives

* `return_time_zeros_bound`: `2 ^ (2 (n (n+1) - a n) + 1) ≤ n ^ (2 n)` for `n ≥ 2`,
* `return_time_log2_sharp`: `a n ≥ n² + n - n log₂ n + 1/2` for `n ≥ 2` (real `log₂`),
* `return_time_log2_ferudun`: `a n ≥ n² - n log₂ n + 1` for `n ≥ 1`, Ferudun's stated form.
-/

namespace OeisA399658

/-- Number of zeros among the binary digits of `s` (`nz 0 = 0`). -/
def nz (s : ℕ) : ℕ := (Nat.digits 2 s).count 0

theorem nz_zero : nz 0 = 0 := by simp [nz]

theorem nz_odd (t : ℕ) : nz (2 * t + 1) = nz t := by
  unfold nz
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  rw [h1, h2, List.count_cons]
  simp

theorem nz_even (t : ℕ) (ht : 0 < t) : nz (2 * t) = nz t + 1 := by
  unfold nz
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * t) % 2 = 0 := by omega
  have h2 : (2 * t) / 2 = t := by omega
  rw [h1, h2, List.count_cons]
  simp

/-- **Ferudun's binary-zeros lemma.**  If the mirrored coordinate `r + i` is good at level `i`
(in range and not bad), then `r - 1` has at least `i + 1` binary zeros. -/
theorem zeros_of_good (n : ℕ) : ∀ N r i : ℕ, r + i ≤ N → 1 ≤ r → r + 2 * i ≤ 2 * n → i < n →
    ¬ Bad n i ((r : ℤ) + i) → i + 1 ≤ nz (r - 1) := by
  intro N
  induction N with
  | zero => intro r i h1 h2; omega
  | succ N ih =>
    intro r i hN hr hrn hin hgood
    rcases Nat.even_or_odd' r with ⟨q, rfl | rfl⟩
    · -- even: halve at the same level
      have hq : 1 ≤ q := by omega
      have hgq : ¬ Bad n i ((q : ℤ) + i) := by
        intro hb
        apply hgood
        apply bad_closure n i _ _ hb
        push_cast
        exact Int.ModEq.refl _ |>.trans (by ring_nf; exact Int.ModEq.refl _)
      have := ih q i (by omega) hq (by omega) hin hgq
      have e : 2 * q - 1 = 2 * (q - 1) + 1 := by omega
      rw [e, nz_odd]
      exact this
    · -- odd
      cases i with
      | zero =>
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · exfalso
          apply hgood
          exact ⟨0, by simp⟩
        · rw [show 2 * q + 1 - 1 = 2 * q by omega, nz_even q hq]
          omega
      | succ i =>
        -- pass to level `i`, where the coordinate is `r + 1 = 2 (q + 1)`, and halve
        have hg1 : ¬ Bad n i (((2 * (q + 1) : ℕ) : ℤ) + i) := by
          intro hb
          apply hgood
          have := bad_up n i _ (by push_cast; omega) (by push_cast; omega) hb
          convert this using 1
          push_cast; ring
        have hg2 : ¬ Bad n i (((q + 1 : ℕ) : ℤ) + i) := by
          intro hb
          apply hg1
          apply bad_closure n i _ _ hb
          push_cast
          ring_nf
          exact Int.ModEq.refl _
        have := ih (q + 1) i (by omega) (by omega) (by omega) (by omega) hg2
        rw [show q + 1 - 1 = q by omega] at this
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · rw [nz_zero] at this; omega
        · rw [show 2 * q + 1 - 1 = 2 * q by omega, nz_even q hq]
          omega

open scoped Classical in
/-- At level `i` the good coordinates inject into the `s < 2 n` with more than `i` zeros. -/
theorem good_card_le (n i : ℕ) (hi : i < n) :
    2 * n - 2 * i ≤ (badSet n i).card +
      ((Finset.range (2 * n)).filter fun s => i + 1 ≤ nz s).card := by
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc ((i : ℤ) + 1) (2 * n - i)) (fun R => Bad n i R)
  rw [Int.card_Icc] at h2
  have h4 : (badSet n i).card =
      ((Finset.Icc ((i : ℤ) + 1) (2 * n - i)).filter fun R => Bad n i R).card := rfl
  have h3 : ((Finset.Icc ((i : ℤ) + 1) (2 * n - i)).filter fun R => ¬ Bad n i R).card ≤
      ((Finset.range (2 * n)).filter fun s => i + 1 ≤ nz s).card := by
    apply Finset.card_le_card_of_injOn (fun R : ℤ => (R - i - 1).toNat)
    · intro R hR
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hR
      obtain ⟨⟨h1, h2⟩, h3⟩ := hR
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨by omega, ?_⟩
      have hz := zeros_of_good n _ (R - i).toNat i le_rfl (by omega) (by omega) hi
        (by rwa [Int.toNat_of_nonneg (by omega), sub_add_cancel])
      have e : (R - i).toNat - 1 = (R - i - 1).toNat := by omega
      rwa [e] at hz
    · intro R hR R' hR' he
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hR hR'
      simp only at he
      omega
  omega

/-- `∑_{s < N} nz s`. -/
def Zs (N : ℕ) : ℕ := ∑ s ∈ Finset.range N, nz s

open scoped Classical in
/-- **Deficit bound.** `n (n + 1) ≤ a n + ∑_{s < 2 n} nz s`. -/
theorem deficit_le_zeros (n T : ℕ) (h : a n = some T) : n * (n + 1) ≤ T + Zs (2 * n) := by
  have hT := return_time_exact n T h
  have hpt : ∀ i ∈ Finset.range n, 2 * n - 2 * i ≤
      (badSet n i).card + ((Finset.range (2 * n)).filter fun s => i + 1 ≤ nz s).card :=
    fun i hi => good_card_le n i (Finset.mem_range.1 hi)
  have h1 := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← hT, sum_card_filter_comm] at h1
  have h2 : ∑ s ∈ Finset.range (2 * n), ((Finset.range n).filter fun i => i + 1 ≤ nz s).card
      ≤ Zs (2 * n) := by
    apply Finset.sum_le_sum
    intro s _
    calc ((Finset.range n).filter fun i => i + 1 ≤ nz s).card
        ≤ (Finset.range (nz s)).card := Finset.card_le_card (fun i hi => by
          rw [Finset.mem_filter] at hi
          exact Finset.mem_range.2 (by omega))
      _ = nz s := Finset.card_range _
  have h3 := sum_full n n le_rfl
  have h4 : n * (n + 1) = n * n + n := by ring
  have h5 : 2 * n * n = n * n + n * n := by ring
  omega

/-! ## The zero count -/

theorem Zs_succ (N : ℕ) : Zs (N + 1) = Zs N + nz N := Finset.sum_range_succ _ _

theorem Zs_double (N : ℕ) (hN : 1 ≤ N) : Zs (2 * N) + 1 = 2 * Zs N + N := by
  induction N, hN using Nat.le_induction with
  | base => simp [Zs, Finset.sum_range_succ, nz_zero, show nz 1 = 0 from nz_odd 0 ▸ nz_zero]
  | succ N hN ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Zs_succ, Zs_succ, Zs_succ, nz_odd,
      nz_even N (by omega)]
    omega

/-- `F n = ∑_{s < 2 n} nz s`. -/
def Fz (n : ℕ) : ℕ := Zs (2 * n)

theorem Fz_even (m : ℕ) (hm : 1 ≤ m) : Fz (2 * m) + 1 = 2 * Fz m + 2 * m := by
  unfold Fz
  rw [show 2 * (2 * m) = 2 * (2 * m) by rfl, Zs_double (2 * m) (by omega)]

theorem Fz_odd (m : ℕ) (hm : 1 ≤ m) : Fz (2 * m + 1) = Fz m + Fz (m + 1) + 2 * m + 1 := by
  unfold Fz
  have h1 := Zs_double (2 * m + 1) (by omega)
  rw [show 2 * (2 * m + 1) = 2 * (2 * m + 1) by rfl]
  have h2 : Zs (2 * m + 1) = Zs (2 * m) + nz m + 1 := by
    rw [Zs_succ, nz_even m (by omega)]; ring
  have h3 : Zs (2 * (m + 1)) = Zs (2 * m) + 2 * nz m + 1 := by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Zs_succ, Zs_succ, nz_odd, nz_even m (by omega)]
    ring
  omega

theorem Fz_two : Fz 2 = 1 := by
  have := Fz_even 1 le_rfl
  simp only [Nat.mul_one] at this
  have h1 : Fz 1 = 0 := by
    simp [Fz, Zs, Finset.sum_range_succ, nz_zero, show nz 1 = 0 from nz_odd 0 ▸ nz_zero]
  omega

theorem Fz_three : Fz 3 = 4 := by
  have := Fz_odd 1 le_rfl
  simp only [Nat.mul_one, show 2 + 1 = 3 from rfl, show 1 + 1 = 2 from rfl] at this
  have h1 : Fz 1 = 0 := by
    simp [Fz, Zs, Finset.sum_range_succ, nz_zero, show nz 1 = 0 from nz_odd 0 ▸ nz_zero]
  rw [Fz_two, h1] at this
  omega

/-- `2 ^ (2 F(n) + 1) ≤ n ^ (2 n)` for `n ≥ 2`, i.e. `F(n) ≤ n log₂ n - 1/2`. -/
theorem zeros_pow_bound : ∀ n : ℕ, 2 ≤ n → 2 ^ (2 * Fz n + 1) ≤ n ^ (2 * n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm
      · rw [Fz_two]; norm_num
      have hF := Fz_even m (by omega)
      have hIH := ih m (by omega) hm
      generalize Fz m = f at hF hIH
      have e1 : 2 ^ (2 * Fz (2 * m) + 1) * 2 ^ 3 = (2 ^ (2 * f + 1)) ^ 2 * 2 ^ (4 * m) := by
        rw [← pow_add, ← pow_mul, ← pow_add]; congr 1; omega
      have e2 : (2 * m) ^ (2 * (2 * m)) = (m ^ (2 * m)) ^ 2 * 2 ^ (4 * m) := by ring
      have key : 2 ^ (2 * Fz (2 * m) + 1) * 2 ^ 3 ≤ (2 * m) ^ (2 * (2 * m)) * 2 ^ 3 := by
        rw [e1, e2]
        calc (2 ^ (2 * f + 1)) ^ 2 * 2 ^ (4 * m) ≤ (m ^ (2 * m)) ^ 2 * 2 ^ (4 * m) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hIH 2)
          _ ≤ (m ^ (2 * m)) ^ 2 * 2 ^ (4 * m) * 2 ^ 3 := Nat.le_mul_of_pos_right _ (by norm_num)
      exact Nat.le_of_mul_le_mul_right key (by norm_num)
    · rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm
      · rw [Fz_three]; norm_num
      have hF := Fz_odd m (by omega)
      have hA := ih m (by omega) hm
      have hB := ih (m + 1) (by omega) (by omega)
      generalize Fz m = f at hF hA
      generalize Fz (m + 1) = g at hF hB
      rw [hF]
      have he : 2 * (f + g + 2 * m + 1) + 1 = (2 * f + 1) + (2 * g + 1) + (4 * m + 1) := by ring
      rw [he, pow_add, pow_add]
      have hsq : (2 * m) * (2 * (m + 1)) ≤ (2 * m + 1) ^ 2 := by nlinarith
      have hsq2 : 2 * (m + 1) ^ 2 ≤ (2 * m + 1) ^ 2 := by nlinarith
      have e3 : m ^ (2 * m) * (m + 1) ^ (2 * (m + 1)) * 2 ^ (4 * m + 1) =
          ((2 * m) * (2 * (m + 1))) ^ (2 * m) * (2 * (m + 1) ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add,
          show 4 * m + 1 = 2 * m + 2 * m + 1 by ring, pow_add, pow_add]
        ring
      have e4 : ((2 * m + 1) ^ 2) ^ (2 * m) * (2 * m + 1) ^ 2 = (2 * m + 1) ^ (2 * (2 * m + 1)) := by
        rw [← pow_mul, ← pow_add, show 2 * (2 * m) + 2 = 2 * (2 * m + 1) by ring]
      calc 2 ^ (2 * f + 1) * 2 ^ (2 * g + 1) * 2 ^ (4 * m + 1)
          ≤ m ^ (2 * m) * (m + 1) ^ (2 * (m + 1)) * 2 ^ (4 * m + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hB)
        _ = ((2 * m) * (2 * (m + 1))) ^ (2 * m) * (2 * (m + 1) ^ 2) := e3
        _ ≤ ((2 * m + 1) ^ 2) ^ (2 * m) * (2 * m + 1) ^ 2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hsq _) hsq2
        _ = (2 * m + 1) ^ (2 * (2 * m + 1)) := e4

/-! ## The bounds on the return time -/

/-- `2 ^ (2 (n (n + 1) - a n) + 1) ≤ n ^ (2 n)` for `n ≥ 2`. -/
theorem return_time_zeros_bound (n T : ℕ) (hn : 2 ≤ n) (h : a n = some T) :
    2 ^ (2 * (n * (n + 1) - T) + 1) ≤ n ^ (2 * n) := by
  have h1 := deficit_le_zeros n T h
  have h2 := zeros_pow_bound n hn
  refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) h2
  unfold Fz
  omega

/-- `a n ≥ n² + n - n log₂ n + 1/2` for `n ≥ 2`, with `log₂ n = log n / log 2`. -/
theorem return_time_log2_sharp (n T : ℕ) (hn : 2 ≤ n) (h : a n = some T) :
    (n : ℝ) ^ 2 + n - n * (Real.log n / Real.log 2) + 1 / 2 ≤ T := by
  have hb := return_time_zeros_bound n T hn h
  obtain ⟨-, -, hle⟩ := a_spec h
  have hr : ((2 : ℝ) ^ (2 * (n * (n + 1) - T) + 1)) ≤ (n : ℝ) ^ (2 * n) := by exact_mod_cast hb
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow] at hl
  have hc : ((2 * (n * (n + 1) - T) + 1 : ℕ) : ℝ) = 2 * ((n : ℝ) * (n + 1) - T) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle]; push_cast; ring
  rw [hc] at hl
  push_cast at hl
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : (2 * ((n : ℝ) * (n + 1) - T) + 1) / 2 ≤ n * (Real.log n / Real.log 2) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) hL2]
    nlinarith
  nlinarith

/-- **Ferudun's bound** `a n ≥ n² - n log₂ n + 1` for `n ≥ 1`, with `log₂ n = log n / log 2`. -/
theorem return_time_log2_ferudun (n T : ℕ) (hn : 1 ≤ n) (h : a n = some T) :
    (n : ℝ) ^ 2 - n * (Real.log n / Real.log 2) + 1 ≤ T := by
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
  · have := deficit_le_zeros 1 T h
    have hz : Zs (2 * 1) = 0 := by
      simp [Zs, Finset.sum_range_succ, nz_zero, show nz 1 = 0 from nz_odd 0 ▸ nz_zero]
    rw [hz] at this
    have : (2 : ℝ) ≤ T := by exact_mod_cast this
    simp
    linarith
  · have := return_time_log2_sharp n T hn2 h
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

end OeisA399658

#print axioms OeisA399658.zeros_of_good
#print axioms OeisA399658.deficit_le_zeros
#print axioms OeisA399658.zeros_pow_bound
#print axioms OeisA399658.return_time_zeros_bound
#print axioms OeisA399658.return_time_log2_sharp
#print axioms OeisA399658.return_time_log2_ferudun
