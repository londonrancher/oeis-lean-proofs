import OeisProofs.A358338_Count.Count
import OeisProofs.A358338_ConstantBound.Equiv

/-!
# A358338: what a constant error in the count estimates would need

The logarithmic terms in `count_lower` / `count_upper` come from two sources, and each can be
traded for a hypothesis about the even records:

* `count_lower_of_df` : if every deficit at every even record is `≤ M`, then
  `√(2k) ≤ cnt k x + x + M + 3` for `x ≥ 1`.  (Numerically `M = 3` works for all even records
  with record value `≤ 10^5`; whether the deficits are bounded is open.)
* `count_upper_of_F` : if the arithmetic total deficit satisfies `F D ≤ K (2D - 2)`, then
  `cnt k x + x ≤ √(2k) + 2K + 3` for every `x` below the running maximum.
* `F_le_of_count_upper` : conversely, a constant-error upper bound for the counts forces
  `F D = O(D)`.  Hence a constant-error upper bound for the counts is equivalent to
  `F D = O(D)`, which (`a_upper_of_F`, `F_le_of_a_upper`) is equivalent to `a n ≤ √(2n) + O(1)`.
-/

namespace OeisA358338

open Finset

theorem small_table' : ∀ k, k ≤ 12 → ∀ x, x ≤ 3 →
    (dep k x + x - 3) * (dep k x + x - 3) ≤ 2 * k := by decide +kernel

/-- Constant-error lower bound from bounded deficits. -/
theorem count_lower_of_df {M : ℕ} (hM : ∀ D T, AtRec D T → ∀ x, df D T x ≤ M)
    (k x : ℕ) (hk : 1 ≤ k) (hx : 1 ≤ x) :
    Nat.sqrt (2 * k) ≤ cnt k x + x + M + 3 := by
  rw [cnt_eq_dep]
  rcases Nat.lt_or_ge (dep k 1) 5 with hd | hd
  · have := small_k k (by omega)
    have : Nat.sqrt (2 * k) < 5 := by rw [Nat.sqrt_lt]; omega
    omega
  · obtain ⟨D, T, hD, hT, hat, -, hs, -, -, -⟩ := core k hd
    rcases Nat.lt_or_ge x (2 * D - 2) with hx2 | hx2
    · have h1 := hM D T hat x
      unfold df at h1
      have h2 := dep_mono hT.le x
      have h3 : 2 * D - 2 ≤ cap D x + x := by unfold cap; split_ifs <;> omega
      omega
    · omega

/-- After the record of stage `D`, under `F D ≤ K (2 D - 2)`: `2 D ≤ √(2 k) + 2 K + 2`. -/
theorem two_D_le_of_F {K D T k : ℕ} (hF : F D ≤ K * (2 * D - 2)) (h : AtRec D T) (hT : T < k) :
    2 * D ≤ Nat.sqrt (2 * k) + 2 * K + 2 := by
  have hD := h.1
  have h1 := time_exact h
  have h2 := sum_cap_lower D hD
  unfold F at hF
  set s := Nat.sqrt (2 * k)
  have hsq : 2 * k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  set N := 2 * D - 2 with hN
  have hc : K * N = N * K := mul_comm _ _
  have hkey : N * N + 4 ≤ 2 * k + 2 * (N * K) := by omega
  by_contra hcon
  have hbig : s + 2 * K + 1 ≤ N := by omega
  have h5 : N * (s + 2 * K + 1) ≤ N * N := Nat.mul_le_mul le_rfl hbig
  have h6 : (s + 1) * (s + 1) ≤ N * (s + 1) := Nat.mul_le_mul (by omega) le_rfl
  have e : N * (s + 2 * K + 1) = N * (s + 1) + 2 * (N * K) := by ring
  omega

/-- Constant-error upper bound from `F D = O(D)`. -/
theorem count_upper_of_F {K : ℕ} (hK : ∀ D, 3 ≤ D → F D ≤ K * (2 * D - 2))
    (k x : ℕ) (hk : 1 ≤ k) (hx : ∃ i, 1 ≤ i ∧ i ≤ k ∧ x ≤ a i) :
    cnt k x + x ≤ Nat.sqrt (2 * k) + 2 * K + 3 := by
  rw [cnt_eq_dep]
  obtain ⟨i, hi1, hik, hxi⟩ := hx
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [a_eq_pos] at hxi
  rcases Nat.lt_or_ge (dep k 1) 5 with hd | hd
  · have hk12 := small_k k (by omega)
    have := small_pos j (by omega)
    have h := small_table' k hk12 x (by omega)
    have : dep k x + x - 3 ≤ Nat.sqrt (2 * k) := Nat.le_sqrt.2 h
    omega
  · obtain ⟨D, T, hD, hT, hat, hnr, -, -, -, -⟩ := core k hd
    have h2 := two_D_le_of_F (hK D hD) hat hT
    have hp := pos_bound (by omega : 3 ≤ D + 1) (layersT (D + 1)) hnr j (by omega)
    have hc := site_bound (by omega : 3 ≤ D + 1) (layersT (D + 1)) hnr x (by omega)
    have h3 : cap (D + 1) x + x ≤ 2 * D + 1 := by unfold cap; split_ifs <;> omega
    omega

theorem one_le_cnt_self (n : ℕ) (hn : 1 ≤ n) : 1 ≤ cnt n (a n) := by
  rw [cnt_eq_dep]
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [a_eq_pos, dep_succ]
  simp

/-- A constant-error upper bound for the counts forces `F D = O(D)`. -/
theorem F_le_of_count_upper {C : ℕ}
    (hC : ∀ k x, 1 ≤ k → (∃ i, 1 ≤ i ∧ i ≤ k ∧ x ≤ a i) → cnt k x + x ≤ Nat.sqrt (2 * k) + C)
    (D : ℕ) (hD : 3 ≤ D) : F D ≤ (C + 2) * (2 * D - 2) + 2 :=
  F_le_of_a_upper (fun n hn => by
    have := hC n (a n) hn ⟨n, hn, le_rfl, le_rfl⟩
    have := one_le_cnt_self n hn
    omega) D hD

end OeisA358338
