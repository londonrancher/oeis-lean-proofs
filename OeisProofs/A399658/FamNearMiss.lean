import OeisProofs.A399658.Upper

/-!
# A Lean-checked near miss at `n = 2 ^ 107 + 1`

Window: `2n+1 = 2^108 + 3`, `2n-1 = 2^108 + 1`, `2n-3 = 2^108 - 1`.
Multiples of the orders of `2`: `L0 = 20598338374489071070159500` (the exact order, found by
factoring `2^108+3` outside Lean; Lean only checks `2^L0 ≡ 1`), `L1 = 216`, `L2 = 108`.
The upper-bound family of `Upper.lean` with `k = 3` gives
`n (n+1) - a n ≥ 6 n - 6 - (L0 + L0·216 + L0·216·108) ≥ 5.997 n`,
i.e. `a n ≤ n² - 4.997 n`.  So the constant `5` in the conjectured `a n ≥ n² - 5 n` cannot be
lowered below `4.997`.

`2^L0 mod (2^108+3)` is checked by a fuel-bounded binary exponentiation `pmf`
(`pmf_eq` proves it equals `b ^ e % m`), evaluated with `decide +kernel`.
-/

namespace OeisA399658W6

def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | k + 1, b, e, m =>
    if e % 2 = 1 then pmf k (b * b % m) (e / 2) m * b % m else pmf k (b * b % m) (e / 2) m

theorem pmf_eq (k b e m : ℕ) (he : e < 2 ^ k) : pmf k b e m = b ^ e % m := by
  induction k generalizing b e with
  | zero =>
    have : e = 0 := by simpa using he
    subst this; simp [pmf]
  | succ k ih =>
    have he2 : e / 2 < 2 ^ k := by
      rw [pow_succ] at he; omega
    have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    simp only [pmf]
    rw [ih _ _ he2, ← Nat.pow_mod]
    split_ifs with h
    · rw [hsplit, h, pow_one, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    · have h0 : e % 2 = 0 := by omega
      rw [hsplit, h0, pow_zero, mul_one]

theorem fam_pmf : pmf 90 2 20598338374489071070159500 324518553658426726783156020576259 = 1 := by
  decide +kernel

theorem fam_ord0 : 2 ^ 20598338374489071070159500 % 324518553658426726783156020576259 = 1 := by
  rw [← pmf_eq 90 _ _ _ (by norm_num)]; exact fam_pmf

theorem fam_ord12 : (2 ^ 216 % 324518553658426726783156020576257 = 1) ∧
    (2 ^ 108 % 324518553658426726783156020576255 = 1) := by decide +kernel

open OeisA399658 in
theorem near_miss_pow107 (t : ℕ) (h : a 162259276829213363391578010288129 = some t) :
    (t : ℤ) + (6 * 162259276829213363391578010288129 - 6) ≤
      162259276829213363391578010288129 * (162259276829213363391578010288129 + 1) +
        (20598338374489071070159500 + 20598338374489071070159500 * 216 +
          20598338374489071070159500 * 216 * 108) := by
  obtain ⟨o1, o2⟩ := fam_ord12
  have o0 := fam_ord0
  let L : ℕ → ℕ := fun i => if i = 0 then 20598338374489071070159500 else if i = 1 then 216 else 108
  have hL : ∀ i, i < 3 → 0 < L i ∧
      (2 : ℤ) ^ (L i) ≡ 1 [ZMOD (2 * ((162259276829213363391578010288129 : ℕ) : ℤ) + 1 - 2 * i)] := by
    intro i hi
    interval_cases i
    · refine ⟨by simp [L], ?_⟩
      have := Int.natCast_modEq_iff.2
        (show 2 ^ 20598338374489071070159500 ≡ 1 [MOD 324518553658426726783156020576259] from o0)
      push_cast at this
      simpa [L] using this
    · refine ⟨by simp [L], ?_⟩
      have := Int.natCast_modEq_iff.2 (show 2 ^ 216 ≡ 1 [MOD 324518553658426726783156020576257] from o1)
      push_cast at this
      simpa [L] using this
    · refine ⟨by simp [L], ?_⟩
      have := Int.natCast_modEq_iff.2 (show 2 ^ 108 ≡ 1 [MOD 324518553658426726783156020576255] from o2)
      push_cast at this
      simpa [L] using this
  have hb := return_time_upper_bound 162259276829213363391578010288129 3 t L (by norm_num) hL h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, L] at hb
  norm_num at hb ⊢
  linarith

open OeisA399658 in
/-- The deficit at `n = 2^107 + 1` is at least `5.997 n`, stated as
`1000 · a n + 5997 · n ≤ 1000 · n (n + 1)`, i.e. `a n ≤ n² - 4.997 n`. -/
theorem deficit_ge_5997_pow107 (t : ℕ) (h : a 162259276829213363391578010288129 = some t) :
    1000 * t + 5997 * 162259276829213363391578010288129 ≤
      1000 * (162259276829213363391578010288129 * (162259276829213363391578010288129 + 1)) := by
  have hb := near_miss_pow107 t h
  have : (1000 * t + 5997 * 162259276829213363391578010288129 : ℤ) ≤
      1000 * (162259276829213363391578010288129 * (162259276829213363391578010288129 + 1)) := by
    norm_num at hb ⊢; linarith
  exact_mod_cast this


/-! ## A sharper near miss at `n = 2 ^ 169 + 1`

Window `2n+1 = 2^170 + 3`, `2n-1 = 2^170 + 1`, `2n-3 = 2^170 - 1`, with
`L0 = 3182144758717918745663515867616959439147400` (exact order of `2` mod `2^170+3`, from a factorisation outside Lean;
Lean checks only `2^L0 ≡ 1`), `L1 = 340`, `L2 = 170`.  Result: `n (n+1) - a n ≥ 5.9997 n`. -/

theorem fam170_pmf : pmf 150 2 3182144758717918745663515867616959439147400 1496577676626844588240573268701473812127674924007427 = 1 := by
  decide +kernel

theorem fam170_ord0 : 2 ^ 3182144758717918745663515867616959439147400 % 1496577676626844588240573268701473812127674924007427 = 1 := by
  rw [← pmf_eq 150 _ _ _ (by norm_num)]; exact fam170_pmf

theorem fam170_ord12 : (2 ^ 340 % 1496577676626844588240573268701473812127674924007425 = 1) ∧ (2 ^ 170 % 1496577676626844588240573268701473812127674924007423 = 1) := by decide +kernel

open OeisA399658 in
theorem near_miss_pow169 (t : ℕ) (h : a 748288838313422294120286634350736906063837462003713 = some t) :
    (t : ℤ) + (6 * 748288838313422294120286634350736906063837462003713 - 6) ≤ 748288838313422294120286634350736906063837462003713 * (748288838313422294120286634350736906063837462003713 + 1) +
        (3182144758717918745663515867616959439147400 + 3182144758717918745663515867616959439147400 * 340 + 3182144758717918745663515867616959439147400 * 340 * 170) := by
  obtain ⟨o1, o2⟩ := fam170_ord12
  have o0 := fam170_ord0
  let L : ℕ → ℕ := fun i => if i = 0 then 3182144758717918745663515867616959439147400 else if i = 1 then 340 else 170
  have hL : ∀ i, i < 3 → 0 < L i ∧
      (2 : ℤ) ^ (L i) ≡ 1 [ZMOD (2 * ((748288838313422294120286634350736906063837462003713 : ℕ) : ℤ) + 1 - 2 * i)] := by
    intro i hi
    interval_cases i
    · refine ⟨by simp [L], ?_⟩
      have := Int.natCast_modEq_iff.2 (show 2 ^ 3182144758717918745663515867616959439147400 ≡ 1 [MOD 1496577676626844588240573268701473812127674924007427] from o0)
      push_cast at this
      simpa [L] using this
    · refine ⟨by simp [L], ?_⟩
      have := Int.natCast_modEq_iff.2 (show 2 ^ 340 ≡ 1 [MOD 1496577676626844588240573268701473812127674924007425] from o1)
      push_cast at this
      simpa [L] using this
    · refine ⟨by simp [L], ?_⟩
      have := Int.natCast_modEq_iff.2 (show 2 ^ 170 ≡ 1 [MOD 1496577676626844588240573268701473812127674924007423] from o2)
      push_cast at this
      simpa [L] using this
  have hb := return_time_upper_bound 748288838313422294120286634350736906063837462003713 3 t L (by norm_num) hL h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, L] at hb
  norm_num at hb ⊢
  linarith

open OeisA399658 in
/-- At `n = 2^169 + 1`: `n (n+1) - a n ≥ 5.9997 n`, i.e. `a n ≤ n² - 4.9997 n`. -/
theorem deficit_ge_59997_pow169 (t : ℕ) (h : a 748288838313422294120286634350736906063837462003713 = some t) :
    100000 * t + 599970 * 748288838313422294120286634350736906063837462003713 ≤ 100000 * (748288838313422294120286634350736906063837462003713 * (748288838313422294120286634350736906063837462003713 + 1)) := by
  have hb := near_miss_pow169 t h
  have : (100000 * t + 599970 * 748288838313422294120286634350736906063837462003713 : ℤ) ≤ 100000 * (748288838313422294120286634350736906063837462003713 * (748288838313422294120286634350736906063837462003713 + 1)) := by
    norm_num at hb ⊢; linarith
  exact_mod_cast this

/-! ## The sharpest near miss found: `n = 2 ^ 249`

Window `2n+1 = 2^250 + 1`, `2n-1 = 2^250 - 1`, `2n-3 = 2^250 - 3`, with `L0 = 500`, `L1 = 250`,
`L2 = 33117569205360462488242261624378136495623742849049819596393078580` (exact order of `2` mod `2^250-3`, from a sympy factorisation outside Lean; Lean checks
only `2^L2 ≡ 1`).  Result: `n (n+1) - a n ≥ 5.99999 n`, i.e. `a n ≤ n² - 4.99999 n`. -/

theorem fam250_pmf : pmf 220 2 33117569205360462488242261624378136495623742849049819596393078580 1809251394333065553493296640760748560207343510400633813116524750123642650621 = 1 := by
  decide +kernel

theorem fam250_ord2 : 2 ^ 33117569205360462488242261624378136495623742849049819596393078580 % 1809251394333065553493296640760748560207343510400633813116524750123642650621 = 1 := by
  rw [← pmf_eq 220 _ _ _ (by norm_num)]; exact fam250_pmf

theorem fam250_ord01 : (2 ^ 500 % 1809251394333065553493296640760748560207343510400633813116524750123642650625 = 1) ∧ (2 ^ 250 % 1809251394333065553493296640760748560207343510400633813116524750123642650623 = 1) := by decide +kernel

open OeisA399658 in
theorem near_miss_pow249 (t : ℕ) (h : a 904625697166532776746648320380374280103671755200316906558262375061821325312 = some t) :
    (t : ℤ) + (6 * 904625697166532776746648320380374280103671755200316906558262375061821325312 - 6) ≤ 904625697166532776746648320380374280103671755200316906558262375061821325312 * (904625697166532776746648320380374280103671755200316906558262375061821325312 + 1) +
        (500 + 500 * 250 + 500 * 250 * 33117569205360462488242261624378136495623742849049819596393078580) := by
  obtain ⟨o0, o1⟩ := fam250_ord01
  have o2 := fam250_ord2
  let L : ℕ → ℕ := fun i => if i = 0 then 500 else if i = 1 then 250 else 33117569205360462488242261624378136495623742849049819596393078580
  have hL : ∀ i, i < 3 → 0 < L i ∧
      (2 : ℤ) ^ (L i) ≡ 1 [ZMOD (2 * ((904625697166532776746648320380374280103671755200316906558262375061821325312 : ℕ) : ℤ) + 1 - 2 * i)] := by
    intro i hi
    interval_cases i
    · refine ⟨by simp [L], ?_⟩
      have := Int.natCast_modEq_iff.2 (show 2 ^ 500 ≡ 1 [MOD 1809251394333065553493296640760748560207343510400633813116524750123642650625] from o0)
      push_cast at this
      simpa [L] using this
    · refine ⟨by simp [L], ?_⟩
      have := Int.natCast_modEq_iff.2 (show 2 ^ 250 ≡ 1 [MOD 1809251394333065553493296640760748560207343510400633813116524750123642650623] from o1)
      push_cast at this
      simpa [L] using this
    · refine ⟨by simp [L], ?_⟩
      have := Int.natCast_modEq_iff.2 (show 2 ^ 33117569205360462488242261624378136495623742849049819596393078580 ≡ 1 [MOD 1809251394333065553493296640760748560207343510400633813116524750123642650621] from o2)
      push_cast at this
      simpa [L] using this
  have hb := return_time_upper_bound 904625697166532776746648320380374280103671755200316906558262375061821325312 3 t L (by norm_num) hL h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, L] at hb
  norm_num at hb ⊢
  linarith

open OeisA399658 in
/-- At `n = 2^249`: `n (n+1) - a n ≥ 5.99999 n`, i.e. `a n ≤ n² - 4.99999 n`. -/
theorem deficit_ge_599999_pow249 (t : ℕ) (h : a 904625697166532776746648320380374280103671755200316906558262375061821325312 = some t) :
    1000000 * t + 5999990 * 904625697166532776746648320380374280103671755200316906558262375061821325312 ≤ 1000000 * (904625697166532776746648320380374280103671755200316906558262375061821325312 * (904625697166532776746648320380374280103671755200316906558262375061821325312 + 1)) := by
  have hb := near_miss_pow249 t h
  have : (1000000 * t + 5999990 * 904625697166532776746648320380374280103671755200316906558262375061821325312 : ℤ) ≤ 1000000 * (904625697166532776746648320380374280103671755200316906558262375061821325312 * (904625697166532776746648320380374280103671755200316906558262375061821325312 + 1)) := by
    norm_num at hb ⊢; linarith
  exact_mod_cast this

end OeisA399658W6

#print axioms OeisA399658W6.pmf_eq
#print axioms OeisA399658W6.near_miss_pow107
#print axioms OeisA399658W6.deficit_ge_5997_pow107
#print axioms OeisA399658W6.near_miss_pow169
#print axioms OeisA399658W6.deficit_ge_59997_pow169
#print axioms OeisA399658W6.near_miss_pow249
#print axioms OeisA399658W6.deficit_ge_599999_pow249
