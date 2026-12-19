import OeisProofs.A358338_ConstantBound.Exact
import OeisProofs.A358338_ConstantBound.Bound

/-!
# A358338: `a n - √(2 n)` is bounded iff the arithmetic deficit `F D` is `O(D)`

`F D = Σ_{1 ≤ l < 2 D} |U D l|` is defined without reference to the walk (`Exact.lean`).

* `a_upper_of_F` : if `F D ≤ K (2 D - 2)` for all `D ≥ 3`, then `a n ≤ √(2 n) + 2 K + 1`.
* `F_le_of_a_upper` : if `a n ≤ √(2 n) + C` for all `n ≥ 1`, then
  `F D ≤ (C + 2) (2 D - 2) + 2` for all `D ≥ 3`.
* `a_upper_of_F3` : the same as the first item with only the levels `l ≥ 3` constrained.
-/

namespace OeisA358338

open Finset

/-- The arithmetic total deficit. -/
noncomputable def F (D : ℕ) : ℕ := ∑ l ∈ Ico 1 (2 * D), (U D l).card

/-- Every `D ≥ 3` has an even-record state. -/
theorem atRec_exists (D : ℕ) (hD : 3 ≤ D) : ∃ T, AtRec D T := by
  obtain ⟨t, -, ht⟩ := hit_upper (2 * D - 2) (by omega)
  obtain ⟨T, -, hT⟩ := atRec_of_reach D hD t (by omega)
  exact ⟨T, hT⟩

theorem pos_after_rec {D T : ℕ} (h : AtRec D T) : pos (T + 1) = 2 * D - 2 := by
  have := pos_succ T
  rw [h.2.1] at this
  have := h.2.2.1
  omega

/-- The upper half of the equivalence, from a bound `G` on the total deficit. -/
theorem a_upper_of_total {K : ℕ}
    (hK : ∀ D T, AtRec D T → ∑ x ∈ range (2 * D - 2), df D T x ≤ K * (2 * D - 2))
    (n : ℕ) (hn : 1 ≤ n) : a n ≤ Nat.sqrt (2 * n) + 2 * K + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [a_eq_pos]
  set v := pos t with hv
  by_cases hv3 : v ≤ 3
  · have hvt : v ≤ t := pos_le t
    have : v - 1 ≤ Nat.sqrt (2 * (t + 1)) := by
      rw [Nat.le_sqrt]
      have : (v - 1) * (v - 1) ≤ 2 * v + 2 := by interval_cases v <;> omega
      omega
    omega
  set D := (v + 2) / 2 with hDdef
  have hD : 3 ≤ D := by omega
  have hN : 2 * D - 2 ≤ v := by omega
  have hN' : v ≤ 2 * D - 2 + 1 := by omega
  obtain ⟨T, hT, hat⟩ := atRec_of_reach D hD t (by omega)
  have h1 := sum_cap_eq hat
  have h1' := hK D T hat
  have h2 := sum_cap_lower D hD
  set N := 2 * D - 2
  set c := K
  set s := Nat.sqrt (2 * (t + 1))
  have hc : c * N = N * c := mul_comm _ _
  have hkey : N * N + 4 ≤ 2 * (t + 1) + 2 * (N * c) := by omega
  have hsq : 2 * (t + 1) < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  by_contra hcon
  have hbig : s + 2 * c + 1 ≤ N := by omega
  have h5 : N * (s + 2 * c + 1) ≤ N * N := Nat.mul_le_mul le_rfl hbig
  have h6 : (s + 1) * (s + 1) ≤ N * (s + 1) := Nat.mul_le_mul (by omega) le_rfl
  have e : N * (s + 2 * c + 1) = N * (s + 1) + 2 * (N * c) := by ring
  omega

/-- **Arithmetic ⇒ walk.** -/
theorem a_upper_of_F {K : ℕ} (hK : ∀ D, 3 ≤ D → F D ≤ K * (2 * D - 2)) (n : ℕ) (hn : 1 ≤ n) :
    a n ≤ Nat.sqrt (2 * n) + 2 * K + 1 :=
  a_upper_of_total (fun D T h => by rw [df_sum_U h]; exact hK D h.1) n hn

/-- **Arithmetic ⇒ walk, levels `≥ 3` only.** -/
theorem a_upper_of_F3 {K : ℕ}
    (hK : ∀ D, 3 ≤ D → ∑ l ∈ Ico 3 (2 * D), (U D l).card ≤ K * (2 * D - 2))
    (n : ℕ) (hn : 1 ≤ n) : a n ≤ Nat.sqrt (2 * n) + 2 * K + 5 := by
  have := a_upper_of_total (K := K + 2) (fun D T h => by
    rw [df_sum_U h]
    have hD := h.1
    rw [sum_eq_sum_Ico_succ_bot (by omega : 1 < 2 * D),
      sum_eq_sum_Ico_succ_bot (by omega : 1 + 1 < 2 * D)]
    simp only [Nat.reduceAdd]
    have h1 := card_Sl_le (D := D) (T := T) 1
    have h2 := card_Sl_le (D := D) (T := T) 2
    rw [Sl_eq_U h] at h1 h2
    have h3 := hK D hD
    have e : (K + 2) * (2 * D - 2) = K * (2 * D - 2) + 2 * (2 * D - 2) := by ring
    omega) n hn
  omega

/-- **Walk ⇒ arithmetic.** -/
theorem F_le_of_a_upper {C : ℕ} (hC : ∀ n, 1 ≤ n → a n ≤ Nat.sqrt (2 * n) + C)
    (D : ℕ) (hD : 3 ≤ D) : F D ≤ (C + 2) * (2 * D - 2) + 2 := by
  obtain ⟨T, hat⟩ := atRec_exists D hD
  have h1 := time_exact hat
  have h2 := sum_cap_upper D hD
  have h3 := hC (T + 2) (by omega)
  rw [show T + 2 = (T + 1) + 1 by omega, a_eq_pos, pos_after_rec hat] at h3
  unfold F
  set N := 2 * D - 2
  set G := ∑ l ∈ Ico 1 (2 * D), (U D l).card
  set s := Nat.sqrt (2 * (T + 1 + 1))
  have hs : s * s ≤ 2 * (T + 1 + 1) := Nat.sqrt_le _
  by_cases hNC : N ≤ C
  · have h4 : N * (N + 3) ≤ N * (2 * C + 4) := Nat.mul_le_mul le_rfl (by omega)
    have e : N * (2 * C + 4) = 2 * ((C + 2) * N) := by ring
    omega
  · have hsN : N - C ≤ s := by omega
    have h5 : (N - C) * (N - C) ≤ s * s := Nat.mul_le_mul hsN hsN
    obtain ⟨M, hM⟩ : ∃ M, N = M + C := ⟨N - C, by omega⟩
    rw [hM, Nat.add_sub_cancel] at h5
    have e1 : N * (N + 3) = M * M + 2 * (M * C) + C * C + 3 * M + 3 * C := by rw [hM]; ring
    have e2 : (C + 2) * N = M * C + 2 * M + C * C + 2 * C := by rw [hM]; ring
    omega

end OeisA358338
