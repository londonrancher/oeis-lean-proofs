import OeisProofs.A340488_Sigrist.Sigrist

/-!
# Sigrist's periodicity conjecture for OEIS A340488: final statements

All statements use `Nat.nth (fun i => 1 ≤ i ∧ a i = n) (k - 1)`, the index of the `k`-th
occurrence of `n` in A340488 (offset 1); for `k = 1` this is A340494(n).  Differences are taken
in `ℤ`.
-/

namespace OeisA340488

/-- The `k`-th occurrence exists for every `k ≥ 1` and every `n`, and `Nat.nth` finds it. -/
theorem kth_occurrence (k n : ℕ) (hk : 1 ≤ k) :
    1 ≤ Nat.nth (fun i => 1 ≤ i ∧ a i = n) (k - 1) ∧
    a (Nat.nth (fun i => 1 ≤ i ∧ a i = n) (k - 1)) = n ∧
    ((List.range' 1 (Nat.nth (fun i => 1 ≤ i ∧ a i = n) (k - 1) - 1)).map a).count n = k - 1 :=
  b_spec k n hk

/-- A340494 (first occurrence) for `n < 8`: `1, 3, 6, 8, 16, 18, 21, 23`. -/
theorem first_occurrences :
    (List.range 8).map (fun n => Nat.nth (fun i => 1 ≤ i ∧ a i = n) 0) =
      [1, 3, 6, 8, 16, 18, 21, 23] := by
  show (List.range 8).map (fun n => b 1 n) = _
  simp [List.range_succ, b_1_0, b_1_1, b_1_2, b_1_3, b_1_4, b_1_5, b_1_6, b_1_7]

/-- **Sigrist's conjecture, `k = 2`**: `b₂(n) - b₁(n) = 1` for all `n` (period `(1)`). -/
theorem sigrist_k2 (n : ℕ) :
    (Nat.nth (fun i => 1 ≤ i ∧ a i = n) 1 : ℤ) - Nat.nth (fun i => 1 ≤ i ∧ a i = n) 0 = 1 :=
  sigrist_two n

/-- **Sigrist's conjecture, `k = 3`**: period `(4, 10, 4, 4)`. -/
theorem sigrist_k3 (n : ℕ) :
    (Nat.nth (fun i => 1 ≤ i ∧ a i = n) 2 : ℤ) - Nat.nth (fun i => 1 ≤ i ∧ a i = n) 0 =
      ([4, 10, 4, 4] : List ℤ).getD (n % 4) 0 :=
  sigrist_3 n

/-- **Sigrist's conjecture, `k = 4`**: period `(10, 32, 30, 6, 10, 14, 12, 6)`. -/
theorem sigrist_k4 (n : ℕ) :
    (Nat.nth (fun i => 1 ≤ i ∧ a i = n) 3 : ℤ) - Nat.nth (fun i => 1 ≤ i ∧ a i = n) 0 =
      ([10, 32, 30, 6, 10, 14, 12, 6] : List ℤ).getD (n % 8) 0 :=
  sigrist_4 n

/-- `k = 5`: period `(14, 34, 35, 35, 14, 16, 19, 21)`. -/
theorem sigrist_k5 (n : ℕ) :
    (Nat.nth (fun i => 1 ≤ i ∧ a i = n) 4 : ℤ) - Nat.nth (fun i => 1 ≤ i ∧ a i = n) 0 =
      ([14, 34, 35, 35, 14, 16, 19, 21] : List ℤ).getD (n % 8) 0 :=
  sigrist_5 n

/-- `k = 6`: period `(30, 48, 43, 37, 36, 20, 21, 25)`. -/
theorem sigrist_k6 (n : ℕ) :
    (Nat.nth (fun i => 1 ≤ i ∧ a i = n) 5 : ℤ) - Nat.nth (fun i => 1 ≤ i ∧ a i = n) 0 =
      ([30, 48, 43, 37, 36, 20, 21, 25] : List ℤ).getD (n % 8) 0 :=
  sigrist_6 n

/-- The periods for `k = 3, 4, 5, 6` are not shorter (the least periods are `4, 8, 8, 8`). -/
theorem sigrist_least_periods :
    (¬ ∀ n, D 3 (n + 2) = D 3 n) ∧ (¬ ∀ n, D 4 (n + 4) = D 4 n) ∧
    (¬ ∀ n, D 5 (n + 4) = D 5 n) ∧ (¬ ∀ n, D 6 (n + 4) = D 6 n) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h 1; rw [sigrist_3, sigrist_3] at this; simp at this
  · have := h 1; rw [sigrist_4, sigrist_4] at this; simp at this
  · have := h 1; rw [sigrist_5, sigrist_5] at this; simp at this
  · have := h 0; rw [sigrist_6, sigrist_6] at this; simp at this

/-- **Sigrist's conjecture (general)**: for every `k ≥ 1`, `n ↦ b_k(n) - b_1(n)` is periodic
with period a power of two.  Explicitly, any `2 ^ H` with `H ≥ 2` and `k ≤ 3 · 2 ^ (H - 2)` is
a period (see `sigrist_period`); `sigrist` gives `m = k + 2`. -/
theorem sigrist_general (k : ℕ) (hk : 1 ≤ k) : ∃ m, ∀ n,
    (Nat.nth (fun i => 1 ≤ i ∧ a i = n + 2 ^ m) (k - 1) : ℤ) -
      Nat.nth (fun i => 1 ≤ i ∧ a i = n + 2 ^ m) 0 =
    (Nat.nth (fun i => 1 ≤ i ∧ a i = n) (k - 1) : ℤ) - Nat.nth (fun i => 1 ≤ i ∧ a i = n) 0 :=
  sigrist k hk

/-- Explicit period: for `H ≥ 2` and `1 ≤ k ≤ 3 · 2 ^ (H - 2)`, `2 ^ H` is a period. -/
theorem sigrist_general_explicit (k H : ℕ) (hk : 1 ≤ k) (hH : 2 ≤ H) (hkH : k ≤ 3 * 2 ^ (H - 2))
    (n : ℕ) :
    (Nat.nth (fun i => 1 ≤ i ∧ a i = n + 2 ^ H) (k - 1) : ℤ) -
      Nat.nth (fun i => 1 ≤ i ∧ a i = n + 2 ^ H) 0 =
    (Nat.nth (fun i => 1 ≤ i ∧ a i = n) (k - 1) : ℤ) - Nat.nth (fun i => 1 ≤ i ∧ a i = n) 0 :=
  sigrist_period k H hk hH hkH n

end OeisA340488
