import OeisProofs.A340488_Sigrist.Shift

/-!
# Sigrist's periodicity conjecture for OEIS A340488

`b k n` is the index of the `k`-th occurrence of `n` in A340488 (`b 1 = A340494`), and
`D k n = b k n - b 1 n` (in `ℤ`).  Rémy Sigrist (Jan 10 2021) conjectured that for every fixed
`k ≥ 1` the sequence `n ↦ D k n` is periodic with period a power of `2`, with periods
`(1)`, `(4, 10, 4, 4)`, `(10, 32, 30, 6, 10, 14, 12, 6)` for `k = 2, 3, 4`.

Key fact (`b_shift`): for `w < 2 ^ h` and `1 ≤ k ≤ Cp h w`,
`b k (2 ^ h + w) = lenQ h + 1 + b k w`, because the first `Cp h w` occurrences of `2 ^ h + w`
all lie in the copy of block `h` at `2 ^ h`, which is the xor-translate of block `h` at `0`.
Hence `D k (2 ^ h + w) = D k w`, and since `Cp h w ≥ 3 · 2 ^ (h - 2)`, `D k n` only depends on
`n mod 2 ^ H` as soon as `k ≤ 3 · 2 ^ (H - 2)`.
-/

namespace OeisA340488

set_option linter.unusedVariables false

/-- Every value has a `k`-th occurrence, for every `k ≥ 1`. -/
theorem exists_kth (k v : ℕ) (hk : 1 ≤ k) : ∃ t, pos t = v ∧ dep t v = k - 1 := by
  have hv : v < 2 ^ (v + k + 2) := by
    have := Nat.lt_two_pow_self (n := v + k + 2); omega
  have hc : k ≤ Cp (v + k + 2) v := by
    have h1 := Cp_ge_three (v + k) v hv
    have h2 := Nat.lt_two_pow_self (n := v + k)
    have h3 : (2 : ℕ) ^ k ≤ 2 ^ (v + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 := Nat.lt_two_pow_self (n := k)
    omega
  have hd := count_block (v + k + 2) v hv
  rw [count_eq_dep] at hd
  obtain ⟨s, -, h1, h2⟩ := exists_occ v (k - 1) (lenQ (v + k + 2)) (by omega)
  exact ⟨s, h1, h2⟩

/-- `b k v` really is the `k`-th occurrence: `a (b k v) = v`, `b k v ≥ 1`, and exactly `k - 1`
of the terms `a 1, …, a (b k v - 1)` equal `v`. -/
theorem b_spec (k v : ℕ) (hk : 1 ≤ k) :
    1 ≤ b k v ∧ a (b k v) = v ∧ ((List.range' 1 (b k v - 1)).map a).count v = k - 1 := by
  obtain ⟨t, h1, h2⟩ := exists_kth k v hk
  have hb := b_eq t v (k - 1) ⟨h1, h2⟩
  rw [show k - 1 + 1 = k by omega] at hb
  rw [hb, a_eq_pos, Nat.add_sub_cancel, count_eq_dep]
  exact ⟨by omega, h1, h2⟩

/-- **Self-similarity of occurrences.** For `w < 2 ^ h` and `1 ≤ k ≤ Cp h w`, the `k`-th
occurrence of `2 ^ h + w` is `lenQ h + 1` after the `k`-th occurrence of `w`. -/
theorem b_shift (h w k : ℕ) (hw : w < 2 ^ h) (hk : 1 ≤ k) (hkc : k ≤ Cp h w) :
    b k (2 ^ h + w) = lenQ h + 1 + b k w := by
  have hd := count_block h w hw
  rw [count_eq_dep] at hd
  obtain ⟨s, hs, h1, h2⟩ := exists_occ w (k - 1) (lenQ h) (by omega)
  obtain ⟨p2, d2⟩ := second_copy h s (by omega)
  have e1 := b_eq s w (k - 1) ⟨h1, h2⟩
  have e2 := b_eq (lenQ h + 1 + s) (2 ^ h + w) (k - 1)
    ⟨by rw [p2, h1, two_pow_add_eq_xor hw], by rw [two_pow_add_eq_xor hw, d2 w hw, h2]⟩
  rw [show k - 1 + 1 = k by omega] at e1 e2
  rw [e1, e2]; ring

/-- Sigrist's difference `b k n - A340494 n`, in `ℤ`. -/
noncomputable def D (k n : ℕ) : ℤ := (b k n : ℤ) - (b 1 n : ℤ)

theorem D_shift (h w k : ℕ) (hw : w < 2 ^ h) (hk : 1 ≤ k) (hkc : k ≤ Cp h w) :
    D k (2 ^ h + w) = D k w := by
  unfold D
  rw [b_shift h w k hw hk hkc, b_shift h w 1 hw le_rfl (by omega)]
  push_cast; ring

/-- If `k ≤ Cp h w` for all `h ≥ H` and `w < 2 ^ h`, then `D k n` depends only on
`n mod 2 ^ H`. -/
theorem D_mod (k H : ℕ) (hk : 1 ≤ k) (hH : ∀ h w, H ≤ h → w < 2 ^ h → k ≤ Cp h w) :
    ∀ n, D k n = D k (n % 2 ^ H) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 2 ^ H
    · rw [Nat.mod_eq_of_lt hn]
    · have n0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := H); omega
      set h := Nat.log 2 n with hh
      have l1 : 2 ^ h ≤ n := Nat.pow_log_le_self 2 n0
      have l2 : n < 2 ^ (h + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hHh : H ≤ h := by
        by_contra c
        have : 2 ^ (h + 1) ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hw : n - 2 ^ h < 2 ^ h := by rw [pow_succ] at l2; omega
      have e : n = 2 ^ h + (n - 2 ^ h) := by omega
      have hpos : 0 < 2 ^ h := by positivity
      rw [e, D_shift h (n - 2 ^ h) k hw hk (hH h _ hHh hw), ih (n - 2 ^ h) (by omega)]
      congr 1
      have : 2 ^ h = 2 ^ H * 2 ^ (h - H) := by rw [← pow_add]; congr 1; omega
      rw [this, Nat.mul_add_mod]

theorem D_periodic_of (k H : ℕ) (hk : 1 ≤ k) (hH : ∀ h w, H ≤ h → w < 2 ^ h → k ≤ Cp h w)
    (n : ℕ) : D k (n + 2 ^ H) = D k n := by
  rw [D_mod k H hk hH (n + 2 ^ H), D_mod k H hk hH n, Nat.add_mod_right]

/-- For `H ≥ 2` and `k ≤ 3 · 2 ^ (H - 2)`, every `h ≥ H` and `w < 2 ^ h` have `k ≤ Cp h w`. -/
theorem Cp_bound (k H : ℕ) (hH2 : 2 ≤ H) (hk : k ≤ 3 * 2 ^ (H - 2)) :
    ∀ h w, H ≤ h → w < 2 ^ h → k ≤ Cp h w := by
  intro h w hh hw
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 2 := ⟨h - 2, by omega⟩
  have h1 := Cp_ge_three g w hw
  have h2 : (2 : ℕ) ^ (H - 2) ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ## The general conjecture -/

/-- **Sigrist's conjecture (general form).** For every `k ≥ 1` and every `H ≥ 2` with
`k ≤ 3 · 2 ^ (H - 2)`, the sequence `n ↦ b k n - b 1 n` has period `2 ^ H`. -/
theorem sigrist_period (k H : ℕ) (hk : 1 ≤ k) (hH2 : 2 ≤ H) (hkH : k ≤ 3 * 2 ^ (H - 2))
    (n : ℕ) : D k (n + 2 ^ H) = D k n :=
  D_periodic_of k H hk (Cp_bound k H hH2 hkH) n

/-- **Sigrist's conjecture.** For every `k ≥ 1` there is `m` such that `n ↦ b k n - b 1 n`
(`b k n` = index of the `k`-th occurrence of `n`, `b 1 = A340494`) is periodic with period
`2 ^ m`. -/
theorem sigrist (k : ℕ) (hk : 1 ≤ k) : ∃ m, ∀ n,
    (Nat.nth (fun i => 1 ≤ i ∧ a i = n + 2 ^ m) (k - 1) : ℤ) -
      Nat.nth (fun i => 1 ≤ i ∧ a i = n + 2 ^ m) 0 =
    (Nat.nth (fun i => 1 ≤ i ∧ a i = n) (k - 1) : ℤ) - Nat.nth (fun i => 1 ≤ i ∧ a i = n) 0 := by
  refine ⟨k + 2, fun n => ?_⟩
  have := sigrist_period k (k + 2) hk (by omega) (by
    rw [show k + 2 - 2 = k by omega]
    have := Nat.lt_two_pow_self (n := k); omega) n
  exact this

/-! ## Explicit periods for small `k` -/

theorem Cp_ge_two (h w : ℕ) (hh : 1 ≤ h) (hw : w < 2 ^ h) : 2 ≤ Cp h w := by
  rcases h with _ | _ | g
  · omega
  · simp [Cp]
  · show 2 ≤ Cp (g + 2) w
    have := Cp_ge_three g w hw
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

/-- `D k n = D k (n % 2)` for `k ≤ 2`. -/
theorem D_mod_two (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ 2) (n : ℕ) : D k n = D k (n % 2 ^ 1) :=
  D_mod k 1 hk (fun h w hh hw => le_trans hk2 (Cp_ge_two h w hh hw)) n

theorem b_1_0 : b 1 0 = 1 := b_eq 0 0 0 (by decide +kernel)
theorem b_2_0 : b 2 0 = 2 := b_eq 1 0 1 (by decide +kernel)
theorem b_1_1 : b 1 1 = 3 := b_eq 2 1 0 (by decide +kernel)
theorem b_2_1 : b 2 1 = 4 := b_eq 3 1 1 (by decide +kernel)

/-- **Sigrist, `k = 2`:** `b 2 n - b 1 n = 1` for every `n` (period `(1)`). -/
theorem sigrist_two (n : ℕ) : D 2 n = 1 := by
  rw [D_mod_two 2 (by norm_num) le_rfl n]
  have : n % 2 ^ 1 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases (n % 2 ^ 1) <;> simp [D, b_1_0, b_2_0, b_1_1, b_2_1]

/-! ### Table of the first six occurrences of `0, …, 7` (checked by `decide +kernel`) -/

theorem b_3_0 : b 3 0 = 5 := b_eq 4 0 2 (by decide +kernel)
theorem b_4_0 : b 4 0 = 11 := b_eq 10 0 3 (by decide +kernel)
theorem b_5_0 : b 5 0 = 15 := b_eq 14 0 4 (by decide +kernel)
theorem b_6_0 : b 6 0 = 31 := b_eq 30 0 5 (by decide +kernel)
theorem b_3_1 : b 3 1 = 13 := b_eq 12 1 2 (by decide +kernel)
theorem b_4_1 : b 4 1 = 35 := b_eq 34 1 3 (by decide +kernel)
theorem b_5_1 : b 5 1 = 37 := b_eq 36 1 4 (by decide +kernel)
theorem b_6_1 : b 6 1 = 51 := b_eq 50 1 5 (by decide +kernel)
theorem b_1_2 : b 1 2 = 6 := b_eq 5 2 0 (by decide +kernel)
theorem b_2_2 : b 2 2 = 7 := b_eq 6 2 1 (by decide +kernel)
theorem b_3_2 : b 3 2 = 10 := b_eq 9 2 2 (by decide +kernel)
theorem b_4_2 : b 4 2 = 36 := b_eq 35 2 3 (by decide +kernel)
theorem b_5_2 : b 5 2 = 41 := b_eq 40 2 4 (by decide +kernel)
theorem b_6_2 : b 6 2 = 49 := b_eq 48 2 5 (by decide +kernel)
theorem b_1_3 : b 1 3 = 8 := b_eq 7 3 0 (by decide +kernel)
theorem b_2_3 : b 2 3 = 9 := b_eq 8 3 1 (by decide +kernel)
theorem b_3_3 : b 3 3 = 12 := b_eq 11 3 2 (by decide +kernel)
theorem b_4_3 : b 4 3 = 14 := b_eq 13 3 3 (by decide +kernel)
theorem b_5_3 : b 5 3 = 43 := b_eq 42 3 4 (by decide +kernel)
theorem b_6_3 : b 6 3 = 45 := b_eq 44 3 5 (by decide +kernel)
theorem b_1_4 : b 1 4 = 16 := b_eq 15 4 0 (by decide +kernel)
theorem b_2_4 : b 2 4 = 17 := b_eq 16 4 1 (by decide +kernel)
theorem b_3_4 : b 3 4 = 20 := b_eq 19 4 2 (by decide +kernel)
theorem b_4_4 : b 4 4 = 26 := b_eq 25 4 3 (by decide +kernel)
theorem b_5_4 : b 5 4 = 30 := b_eq 29 4 4 (by decide +kernel)
theorem b_6_4 : b 6 4 = 52 := b_eq 51 4 5 (by decide +kernel)
theorem b_1_5 : b 1 5 = 18 := b_eq 17 5 0 (by decide +kernel)
theorem b_2_5 : b 2 5 = 19 := b_eq 18 5 1 (by decide +kernel)
theorem b_3_5 : b 3 5 = 28 := b_eq 27 5 2 (by decide +kernel)
theorem b_4_5 : b 4 5 = 32 := b_eq 31 5 3 (by decide +kernel)
theorem b_5_5 : b 5 5 = 34 := b_eq 33 5 4 (by decide +kernel)
theorem b_6_5 : b 6 5 = 38 := b_eq 37 5 5 (by decide +kernel)
theorem b_1_6 : b 1 6 = 21 := b_eq 20 6 0 (by decide +kernel)
theorem b_2_6 : b 2 6 = 22 := b_eq 21 6 1 (by decide +kernel)
theorem b_3_6 : b 3 6 = 25 := b_eq 24 6 2 (by decide +kernel)
theorem b_4_6 : b 4 6 = 33 := b_eq 32 6 3 (by decide +kernel)
theorem b_5_6 : b 5 6 = 40 := b_eq 39 6 4 (by decide +kernel)
theorem b_6_6 : b 6 6 = 42 := b_eq 41 6 5 (by decide +kernel)
theorem b_1_7 : b 1 7 = 23 := b_eq 22 7 0 (by decide +kernel)
theorem b_2_7 : b 2 7 = 24 := b_eq 23 7 1 (by decide +kernel)
theorem b_3_7 : b 3 7 = 27 := b_eq 26 7 2 (by decide +kernel)
theorem b_4_7 : b 4 7 = 29 := b_eq 28 7 3 (by decide +kernel)
theorem b_5_7 : b 5 7 = 44 := b_eq 43 7 4 (by decide +kernel)
theorem b_6_7 : b 6 7 = 48 := b_eq 47 7 5 (by decide +kernel)

/-- **Sigrist, `k = 3`:** `b 3 n - b 1 n` is `(4, 10, 4, 4)`, period `4`. -/
theorem sigrist_3 (n : ℕ) : D 3 n = ([4, 10, 4, 4] : List ℤ).getD (n % 4) 0 := by
  rw [D_mod 3 2 (by norm_num) (Cp_bound 3 2 (by norm_num) (by norm_num)) n]
  have : n % 2 ^ 2 < 4 := Nat.mod_lt _ (by norm_num)
  rw [show n % 4 = n % 2 ^ 2 by norm_num]
  interval_cases (n % 2 ^ 2) <;> simp [D, b_1_0, b_3_0, b_1_1, b_3_1, b_1_2, b_3_2, b_1_3, b_3_3]

/-- **Sigrist, `k = 4`:** `b 4 n - b 1 n` is `(10, 32, 30, 6, 10, 14, 12, 6)`, period `8`. -/
theorem sigrist_4 (n : ℕ) : D 4 n = ([10, 32, 30, 6, 10, 14, 12, 6] : List ℤ).getD (n % 8) 0 := by
  rw [D_mod 4 3 (by norm_num) (Cp_bound 4 3 (by norm_num) (by norm_num)) n]
  have : n % 2 ^ 3 < 8 := Nat.mod_lt _ (by norm_num)
  rw [show n % 8 = n % 2 ^ 3 by norm_num]
  interval_cases (n % 2 ^ 3) <;> simp [D, b_1_0, b_4_0, b_1_1, b_4_1, b_1_2, b_4_2, b_1_3, b_4_3, b_1_4, b_4_4, b_1_5, b_4_5, b_1_6, b_4_6, b_1_7, b_4_7]

/-- **Sigrist, `k = 5`:** `b 5 n - b 1 n` is `(14, 34, 35, 35, 14, 16, 19, 21)`, period `8`. -/
theorem sigrist_5 (n : ℕ) : D 5 n = ([14, 34, 35, 35, 14, 16, 19, 21] : List ℤ).getD (n % 8) 0 := by
  rw [D_mod 5 3 (by norm_num) (Cp_bound 5 3 (by norm_num) (by norm_num)) n]
  have : n % 2 ^ 3 < 8 := Nat.mod_lt _ (by norm_num)
  rw [show n % 8 = n % 2 ^ 3 by norm_num]
  interval_cases (n % 2 ^ 3) <;> simp [D, b_1_0, b_5_0, b_1_1, b_5_1, b_1_2, b_5_2, b_1_3, b_5_3, b_1_4, b_5_4, b_1_5, b_5_5, b_1_6, b_5_6, b_1_7, b_5_7]

/-- **Sigrist, `k = 6`:** `b 6 n - b 1 n` is `(30, 48, 43, 37, 36, 20, 21, 25)`, period `8`. -/
theorem sigrist_6 (n : ℕ) : D 6 n = ([30, 48, 43, 37, 36, 20, 21, 25] : List ℤ).getD (n % 8) 0 := by
  rw [D_mod 6 3 (by norm_num) (Cp_bound 6 3 (by norm_num) (by norm_num)) n]
  have : n % 2 ^ 3 < 8 := Nat.mod_lt _ (by norm_num)
  rw [show n % 8 = n % 2 ^ 3 by norm_num]
  interval_cases (n % 2 ^ 3) <;> simp [D, b_1_0, b_6_0, b_1_1, b_6_1, b_1_2, b_6_2, b_1_3, b_6_3, b_1_4, b_6_4, b_1_5, b_6_5, b_1_6, b_6_6, b_1_7, b_6_7]

end OeisA340488
