import OeisProofs.A358338_Envelope.Inst
import Mathlib.Analysis.Real.Sqrt

/-!
# A358338 is not bounded by `⌈√(2 n)⌉`

`a` is OEIS A358338 with offset 1: `a 1 = 0` and `a (n + 1) = |a n - #{k ≤ n : a k = a n}|`
(see `OeisA358338.a_one`, `OeisA358338.a_rec`, `OeisA358338.a_values`).
-/

namespace OeisA358338

/-- A term `a n = 10924` with `2 n ≤ 10923 ^ 2`, i.e. `⌈√(2 n)⌉ ≤ 10923 < a n`. -/
theorem exists_big_term : ∃ n, 2 ≤ n ∧ n ≤ 59655813 ∧ a n = 10924 ∧ 2 * n ≤ (a n - 1) ^ 2 := by
  obtain ⟨s, hs, hp⟩ := record_10924
  refine ⟨s + 2, by omega, by omega, ?_, ?_⟩
  · rw [show s + 2 = (s + 1) + 1 from rfl, a_eq_pos, hp]
  · rw [show s + 2 = (s + 1) + 1 from rfl, a_eq_pos, hp]
    norm_num
    omega

/-- **The empirical envelope `a(n) ≤ ⌈√(2 n)⌉` fails.** -/
theorem not_ceil_sqrt_bound : ∃ n : ℕ, 1 ≤ n ∧ (⌈Real.sqrt (2 * n)⌉ : ℤ) < a n := by
  obtain ⟨n, hn2, hn, ha, h2⟩ := exists_big_term
  refine ⟨n, ?_, ?_⟩
  · omega
  · rw [ha] at h2 ⊢
    have hle : Real.sqrt (2 * n) ≤ 10923 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : ((2 * n : ℕ) : ℝ) ≤ ((10923 ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this
      linarith
    have : ⌈Real.sqrt (2 * n)⌉ ≤ (10923 : ℤ) := by
      rw [Int.ceil_le]; exact_mod_cast hle
    push_cast
    omega

/-- The same, with the integer ceiling square root `⌈√m⌉ = Nat.sqrt (m - 1) + 1` (`m ≥ 1`). -/
theorem not_nat_ceil_sqrt_bound : ∃ n : ℕ, 1 ≤ n ∧ Nat.sqrt (2 * n - 1) + 1 < a n := by
  obtain ⟨n, hn2, hn, ha, h2⟩ := exists_big_term
  refine ⟨n, ?_, ?_⟩
  · omega
  · rw [ha] at h2 ⊢
    have : Nat.sqrt (2 * n - 1) < 10923 := by
      rw [Nat.sqrt_lt']
      norm_num at h2 ⊢
      omega
    omega

end OeisA358338

#print axioms OeisA358338.not_ceil_sqrt_bound
#print axioms OeisA358338.not_nat_ceil_sqrt_bound
#print axioms OeisA358338.exists_big_term
#print axioms OeisA358338.a_values
#print axioms OeisA358338.a_rec
