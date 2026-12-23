import OeisProofs.A399658.Upper

/-!
# The order-of-2 barrier for Ferudun's conjecture (OEIS A399658)

Ferudun's conjecture says `a n ≥ n² - 5 n` for every `n`. Here we show, from
`below_conjecture_of_small_orders`, that it forces a lower bound on the orders of `2`
modulo `2^(e+1) + 3` and `2^(e+1) - 3`, for every `e ≥ 2`.

Take `n = 2^e + 1`. Then `2n + 1 = 2^(e+1) + 3`, `2n - 1 = 2^(e+1) + 1`,
`2n - 3 = 2^(e+1) - 1` and `2n - 5 = 2^(e+1) - 3`. The orders of `2` modulo the middle two
are (divisors of) `2(e+1)` and `e+1`, for free. So the conjecture at `n` forces

  `2^(e+1) + 2 ≤ L₀ · (1 + 2(e+1) · (1 + (e+1) · (1 + L₃))) + 12`

for every `L₀ > 0` with `2^L₀ ≡ 1 (mod 2^(e+1)+3)` and every `L₃ > 0` with
`2^L₃ ≡ 1 (mod 2^(e+1)-3)`, in particular for the two multiplicative orders.
Roughly: `2 (e+1)² · ord(2 mod 2^(e+1)+3) · ord(2 mod 2^(e+1)-3) ≳ 2^(e+1)`.

So any proof of the conjecture also proves this exponential lower bound on a product of two
orders of `2`, which elementary arguments do not reach (they give only `L₀ + L₃ ≥ 2(e+1)`).
The conjecture is Alper Ferudun's; this corollary and its formalization are Michael
Archuleta's.
-/

namespace OeisA399658

/-- At `n = 2^e + 1`, the conjectured bound forces the order inequality. -/
theorem order_bound_of_conj_at (e t L0 L3 : ℕ) (he : 2 ≤ e)
    (hL0 : 0 < L0) (h0 : (2 : ℤ) ^ L0 ≡ 1 [ZMOD (2 ^ (e + 1) + 3)])
    (hL3 : 0 < L3) (h3 : (2 : ℤ) ^ L3 ≡ 1 [ZMOD (2 ^ (e + 1) - 3)])
    (h : a (2 ^ e + 1) = some t)
    (hconj : (2 ^ e + 1) ^ 2 ≤ t + 5 * (2 ^ e + 1)) :
    2 * (2 ^ e + 1) ≤ L0 * (1 + (2 * (e + 1)) * (1 + (e + 1) * (1 + L3))) + 12 := by
  by_contra hs
  push Not at hs
  have hn : 4 ≤ 2 ^ e + 1 := by
    have : 4 ≤ 2 ^ e := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    omega
  let L : ℕ → ℕ := fun i =>
    if i = 0 then L0 else if i = 1 then 2 * (e + 1) else if i = 2 then e + 1 else L3
  have hL : ∀ i, i < 4 → 0 < L i ∧
      (2 : ℤ) ^ (L i) ≡ 1 [ZMOD (2 * ((2 ^ e + 1 : ℕ) : ℤ) + 1 - 2 * i)] := by
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi' with rfl | rfl | rfl | rfl
    · refine ⟨by simpa [L] using hL0, ?_⟩
      have hm : (2 * ((2 ^ e + 1 : ℕ) : ℤ) + 1 - 2 * ((0 : ℕ) : ℤ)) = 2 ^ (e + 1) + 3 := by
        push_cast; ring
      rw [hm]; simpa [L] using h0
    · refine ⟨by simp [L], ?_⟩
      have hm : (2 * ((2 ^ e + 1 : ℕ) : ℤ) + 1 - 2 * ((1 : ℕ) : ℤ)) = 2 ^ (e + 1) + 1 := by
        push_cast; ring
      rw [hm]
      simp only [L, one_ne_zero, ↓reduceIte]
      rw [Int.modEq_iff_dvd]
      exact ⟨1 - 2 ^ (e + 1), by rw [pow_mul']; ring⟩
    · refine ⟨by simp [L], ?_⟩
      have hm : (2 * ((2 ^ e + 1 : ℕ) : ℤ) + 1 - 2 * ((2 : ℕ) : ℤ)) = 2 ^ (e + 1) - 1 := by
        push_cast; ring
      rw [hm]
      simp only [L, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      rw [Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩
    · refine ⟨by simpa [L] using hL3, ?_⟩
      have hm : (2 * ((2 ^ e + 1 : ℕ) : ℤ) + 1 - 2 * ((3 : ℕ) : ℤ)) = 2 ^ (e + 1) - 3 := by
        push_cast; ring
      rw [hm]; simpa [L] using h3
  have hs' : L 0 * (1 + L 1 * (1 + L 2 * (1 + L 3))) + 12 < 2 * (2 ^ e + 1) := by
    simpa [L] using hs
  have hlt := below_conjecture_of_small_orders (2 ^ e + 1) t L hn hL hs' h
  omega

/-- **Barrier.** If Ferudun's conjecture `a n ≥ n² - 5 n` holds for every `n`, then for every
`e ≥ 2` and all positive exponents `L₀`, `L₃` with `2^L₀ ≡ 1 (mod 2^(e+1)+3)` and
`2^L₃ ≡ 1 (mod 2^(e+1)-3)` (for instance the two orders of `2`),
`2^(e+1) + 2 ≤ L₀ (1 + 2(e+1)(1 + (e+1)(1 + L₃))) + 12`. -/
theorem order_bound_of_conj
    (hC : ∀ n t : ℕ, a n = some t → n ^ 2 ≤ t + 5 * n)
    (e L0 L3 : ℕ) (he : 2 ≤ e)
    (hL0 : 0 < L0) (h0 : (2 : ℤ) ^ L0 ≡ 1 [ZMOD (2 ^ (e + 1) + 3)])
    (hL3 : 0 < L3) (h3 : (2 : ℤ) ^ L3 ≡ 1 [ZMOD (2 ^ (e + 1) - 3)]) :
    2 * (2 ^ e + 1) ≤ L0 * (1 + (2 * (e + 1)) * (1 + (e + 1) * (1 + L3))) + 12 := by
  obtain ⟨t, ht⟩ := a_isSome (2 ^ e + 1)
  exact order_bound_of_conj_at e t L0 L3 he hL0 h0 hL3 h3 ht (hC _ _ ht)

end OeisA399658

#print axioms OeisA399658.order_bound_of_conj
