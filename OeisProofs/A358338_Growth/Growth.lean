import OeisProofs.A358338_Growth.Deficit
import Mathlib.Data.Nat.Sqrt

/-!
# A358338: the running maximum grows like `√(2 n)`

* `hit_upper`: every `m ≥ 3` is visited by time `((m + 1) (m + 4) + 2) / 2`
  (from `record_exists` with the trivial layer family).
* `hit_lower` / `hit_lower_m`: reaching `m ≥ 4` takes time at least
  `m² / 2 - m (log₂ m + 2)` (from the logarithmic deficit bound `time_lower`).
* `a_upper`: `a n ≤ √(2 n) + 2 log₂ n + 3`.
* `a_max_lower`: some `i ≤ n` has `a i ≥ √(2 n) - 3`.
-/

namespace OeisA358338

open Finset

theorem dep_le (t x : ℕ) : dep t x ≤ t := by
  rw [dep_eq_card]
  exact (card_filter_le _ _).trans (by simp)

theorem pos_le (t : ℕ) : pos t ≤ t := by
  induction t with
  | zero => simp [pos_zero]
  | succ t ih =>
    have := dep_le t (pos t)
    rw [pos_succ]
    omega

theorem tri (n : ℕ) : 2 * ∑ x ∈ range n, (n - x) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h : ∑ x ∈ range n, (n + 1 - x) = ∑ x ∈ range n, (n - x) + n := by
      rw [show ∑ x ∈ range n, (n + 1 - x) = ∑ x ∈ range n, ((n - x) + 1) from
        sum_congr rfl (fun x hx => by rw [mem_range] at hx; omega)]
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
    rw [h, show n + 1 - n = 1 by omega]
    have e : 2 * (∑ x ∈ range n, (n - x) + n + 1) = 2 * ∑ x ∈ range n, (n - x) + 2 * n + 2 := by
      ring
    rw [e, ih]
    ring

/-- Lower bound for the capacity sum. -/
theorem sum_cap_lower (D : ℕ) (hD : 3 ≤ D) :
    (2 * D - 2) * (2 * D - 2) + 2 ≤ 2 * ∑ x ∈ range (2 * D - 2), cap D x := by
  obtain ⟨M, hM⟩ : ∃ M, 2 * D - 2 = M + 1 := ⟨2 * D - 3, by omega⟩
  rw [hM, sum_range_succ']
  have h1 : ∑ x ∈ range M, (M - x) ≤ ∑ x ∈ range M, cap D (x + 1) := by
    apply sum_le_sum
    intro x hx
    rw [mem_range] at hx
    unfold cap
    rw [if_neg (by omega)]
    split_ifs <;> omega
  have h2 := tri M
  have h3 : cap D 0 = D := by unfold cap; simp
  rw [h3]
  have e : (M + 1) * (M + 1) = M * (M + 1) + (M + 1) := by ring
  rw [e]
  omega

/-- Upper bound for the capacity sum. -/
theorem sum_cap_upper (D : ℕ) (hD : 3 ≤ D) :
    2 * ∑ x ∈ range (2 * D - 2), cap D x ≤ (2 * D - 2) * (2 * D - 2 + 3) := by
  have h1 : ∑ x ∈ range (2 * D - 2), cap D x ≤ ∑ x ∈ range (2 * D - 2), ((2 * D - 2 - x) + 1) := by
    apply sum_le_sum
    intro x hx
    rw [mem_range] at hx
    unfold cap
    split_ifs <;> omega
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at h1
  have h2 := tri (2 * D - 2)
  have e : (2 * D - 2) * (2 * D - 2 + 3) = (2 * D - 2) * (2 * D - 2 + 1) + 2 * (2 * D - 2) := by
    ring
  rw [e]
  omega

/-- **Upper bound on hitting times.** Every `m ≥ 3` is visited at some time `t` with
`2 t ≤ (m + 1) (m + 4) + 2`. -/
theorem hit_upper (m : ℕ) (hm : 3 ≤ m) : ∃ t, 2 * t ≤ (m + 1) * (m + 4) + 2 ∧ pos t = m := by
  set D := (m + 3) / 2 with hDdef
  have hD : 3 ≤ D := by omega
  obtain ⟨s, hs, hps⟩ := record_exists hD (layersT D)
    (∑ x ∈ range (2 * D - 2), cap D x + 1) (by simp)
  obtain ⟨s', hs', hps'⟩ := exists_le_of_ge (2 * D - 2 - m) (s + 1) m (by rw [hps]; omega)
  refine ⟨s', ?_, hps'⟩
  have hu := sum_cap_upper D hD
  have hN : 2 * D - 2 ≤ m + 1 := by omega
  have hmul : (2 * D - 2) * (2 * D - 2 + 3) ≤ (m + 1) * (m + 4) :=
    Nat.mul_le_mul hN (by omega)
  omega

/-- **Lower bound on the time of an even record.** If the walk reaches `2 D - 2` by time `t`,
then `Σ cap + 1 ≤ t + (2 D - 2) (log₂ D + 1)`. -/
theorem hit_lower (D : ℕ) (hD : 3 ≤ D) (t : ℕ) (ht : 2 * D - 2 ≤ pos t) :
    ∑ x ∈ range (2 * D - 2), cap D x + 1 ≤ t + (2 * D - 2) * (Nat.log 2 D + 1) := by
  have hex : ∃ u, 2 * D - 2 ≤ pos u := ⟨t, ht⟩
  set t0 := Nat.find hex with ht0
  have h0 : 2 * D - 2 ≤ pos t0 := Nat.find_spec hex
  have hmin : ∀ s, s < t0 → pos s < 2 * D - 2 := by
    intro s hs
    have := Nat.find_min hex hs
    omega
  have hle : t0 ≤ t := Nat.find_min' hex ht
  obtain ⟨h1, hp1, hpt⟩ := first_exceed (2 * D - 2) t0 (by omega) h0 hmin
  have hdep : dep (t0 - 1) 1 + 2 = 2 * D := by
    have := pos_succ (t0 - 1)
    rw [show t0 - 1 + 1 = t0 by omega, hpt, hp1] at this
    omega
  have hnr : NoRec D (t0 - 1) := by
    intro s hs ⟨hs1, hs2⟩
    have := pos_succ s
    rw [hs1] at this
    have := hmin (s + 1) (by omega)
    omega
  have hat : AtRec D (t0 - 1) := ⟨hD, hp1, hdep, hnr⟩
  have := time_lower hat
  omega

/-- **Lower bound on hitting times.** If the walk is at `≥ m` at time `t` (`m ≥ 4`), then
`m² ≤ 2 t + 2 m (log₂ m + 2)`. -/
theorem hit_lower_m (m : ℕ) (hm : 4 ≤ m) (t : ℕ) (ht : m ≤ pos t) :
    m * m ≤ 2 * t + 2 * m * (Nat.log 2 m + 2) := by
  set D := (m + 2) / 2 with hDdef
  have hD : 3 ≤ D := by omega
  have hN : 2 * D - 2 ≤ m := by omega
  have hN' : m ≤ 2 * D - 2 + 1 := by omega
  have h1 := hit_lower D hD t (by omega)
  have h2 := sum_cap_lower D hD
  have hL : Nat.log 2 D ≤ Nat.log 2 m := Nat.log_mono_right (by omega)
  have h3 : (2 * D - 2) * (Nat.log 2 D + 1) ≤ m * (Nat.log 2 m + 1) :=
    Nat.mul_le_mul hN (by omega)
  have h4 : m * m ≤ (2 * D - 2 + 1) * (2 * D - 2 + 1) := Nat.mul_le_mul hN' hN'
  set N := 2 * D - 2
  set L := Nat.log 2 m
  have e1 : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by ring
  have e2 : 2 * m * (L + 2) = 2 * (m * (L + 1)) + 2 * m := by ring
  rw [e2]
  omega

/-- **Upper bound on `a`.** `a n ≤ √(2 n) + 2 log₂ n + 3` for all `n ≥ 1`. -/
theorem a_upper (n : ℕ) (hn : 1 ≤ n) : a n ≤ Nat.sqrt (2 * n) + 2 * Nat.log 2 n + 3 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [a_eq_pos]
  set v := pos t with hv
  by_cases hv3 : v ≤ 3
  · omega
  set D := (v + 2) / 2 with hDdef
  have hD : 3 ≤ D := by omega
  have hN : 2 * D - 2 ≤ v := by omega
  have hN' : v ≤ 2 * D - 2 + 1 := by omega
  have hvt : v ≤ t := pos_le t
  have h1 := hit_lower D hD t (by omega)
  have h2 := sum_cap_lower D hD
  have hL : Nat.log 2 D ≤ Nat.log 2 (t + 1) := Nat.log_mono_right (by omega)
  set N := 2 * D - 2
  set c := Nat.log 2 (t + 1) + 1
  set s := Nat.sqrt (2 * (t + 1))
  have h3 : N * (Nat.log 2 D + 1) ≤ N * c := Nat.mul_le_mul le_rfl (by omega)
  have hkey : N * N + 4 ≤ 2 * (t + 1) + 2 * (N * c) := by omega
  have hsq : 2 * (t + 1) < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  by_contra hc
  have hbig : s + 2 * c + 1 ≤ N := by omega
  have h5 : N * (s + 2 * c + 1) ≤ N * N := Nat.mul_le_mul le_rfl hbig
  have h6 : (s + 1) * (s + 1) ≤ N * (s + 1) := Nat.mul_le_mul (by omega) le_rfl
  have e : N * (s + 2 * c + 1) = N * (s + 1) + 2 * (N * c) := by ring
  omega

/-- **Lower bound on the running maximum.** For `n ≥ 1` some `i ∈ [1, n]` has
`a i ≥ √(2 n) - 3`. -/
theorem a_max_lower (n : ℕ) (hn : 1 ≤ n) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ Nat.sqrt (2 * n) - 3 ≤ a i := by
  set r := Nat.sqrt (2 * n) with hr
  have hr2 : r * r ≤ 2 * n := Nat.sqrt_le _
  by_cases h3 : r ≤ 3
  · exact ⟨1, le_rfl, hn, by omega⟩
  by_cases h5 : r ≤ 5
  · have h16 : 16 ≤ r * r := Nat.mul_le_mul (by omega : 4 ≤ r) (by omega : 4 ≤ r)
    refine ⟨4, by omega, by omega, ?_⟩
    rw [show (4 : ℕ) = 3 + 1 from rfl, a_eq_pos, pos_3]
    omega
  obtain ⟨t, ht, hpt⟩ := hit_upper (r - 3) (by omega)
  refine ⟨t + 1, by omega, ?_, by rw [a_eq_pos, hpt]⟩
  obtain ⟨m, hm⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  rw [hm, show m + 3 - 3 = m by omega] at ht
  rw [hm] at hr2
  have e1 : (m + 3) * (m + 3) = (m + 1) * (m + 4) + m + 5 := by ring
  omega

/-- **Hitting times, in terms of `a`.** Every `m ≥ 3` occurs as `a k` with
`2 k ≤ (m + 1) (m + 4) + 4`. -/
theorem a_hit_upper (m : ℕ) (hm : 3 ≤ m) :
    ∃ k, 1 ≤ k ∧ 2 * k ≤ (m + 1) * (m + 4) + 4 ∧ a k = m := by
  obtain ⟨t, ht, hpt⟩ := hit_upper m hm
  exact ⟨t + 1, by omega, by omega, by rw [a_eq_pos, hpt]⟩

/-- **First occurrences, in terms of `a`.** If `a k ≥ m ≥ 4` then
`m² ≤ 2 k + 2 m (log₂ m + 2)`. -/
theorem a_hit_lower (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (hk : m ≤ a k) :
    m * m ≤ 2 * k + 2 * m * (Nat.log 2 m + 2) := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    have : a 0 = 0 := rfl
    omega
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  rw [a_eq_pos] at hk
  have := hit_lower_m m hm t hk
  omega

end OeisA358338
