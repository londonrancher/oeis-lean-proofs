import OeisProofs.A399658.Sat

namespace OeisA399658

theorem sum_Icc_neg_split (f : ℤ → ℕ) (n : ℕ) :
    ∑ x ∈ Finset.Icc (-(n : ℤ)) n, f x
      = ∑ z ∈ Finset.Icc 1 n, f (-(z : ℤ)) + f 0 + ∑ x ∈ Finset.Icc 1 n, f (x : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hset : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
        = insert (-((n + 1 : ℕ) : ℤ)) (insert (((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) n)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [hset, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega)]
    · ring
    · simp only [Finset.mem_Icc]; push_cast; omega
    · simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega

theorem sum_pow_log (n : ℕ) :
    3 * (∑ c ∈ Finset.Icc 1 n, 2 ^ Nat.log 2 c) + 1 + 2 * (2 ^ Nat.log 2 (n + 1)) ^ 2
      = 3 * (n + 1) * 2 ^ Nat.log 2 (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 := Nat.pow_log_le_self 2 (x := n + 1) (by omega)
    have h2 := Nat.lt_pow_succ_log_self (b := 2) (by omega) (n + 1)
    generalize hk : Nat.log 2 (n + 1) = k at *
    rcases Nat.lt_or_ge (n + 2) (2 ^ (k + 1)) with h | h
    · have h3 : Nat.log 2 (n + 1 + 1) = k := by
        rw [Nat.log_eq_iff (by omega)]
        constructor <;> omega
      rw [h3]
      generalize 2 ^ k = P at *
      nlinarith
    · have h4 : n + 2 = 2 ^ (k + 1) := by omega
      have h3 : Nat.log 2 (n + 1 + 1) = k + 1 := by
        rw [show n + 1 + 1 = 2 ^ (k + 1) by omega]
        exact Nat.log_pow (by omega) _
      rw [h3]
      have hP2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      rw [hP2] at h4 ⊢
      generalize 2 ^ k = P at *
      have : n = 2 * P - 2 := by omega
      obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
      have : n = 2 * Q := by omega
      subst this
      nlinarith

theorem sum_Ico_lin (C : ℤ) (a b : ℕ) (hab : a ≤ b) :
    ∑ z ∈ Finset.Ico a b, (C - 2 * (z : ℤ))
      = ((b : ℤ) - a) * C - ((b : ℤ) * (b - 1) - (a : ℤ) * (a - 1)) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    rcases Nat.lt_or_ge b a with h | h
    · obtain rfl : a = b + 1 := by omega
      simp
    · rw [Finset.sum_Ico_succ_top h, ih h]
      push_cast
      ring

theorem pos_sum_ge {n T : ℕ} (h : a n = some T) :
    ∑ c ∈ Finset.Icc 1 n, 2 ^ Nat.log 2 c ≤ ∑ x ∈ Finset.Icc 1 n, dep T (x : ℤ) := by
  have hre : ∑ c ∈ Finset.Icc 1 n, 2 ^ Nat.log 2 c
      = ∑ x ∈ Finset.Icc 1 n, 2 ^ Nat.log 2 (n + 1 - x) := by
    refine Finset.sum_nbij' (fun c => n + 1 - c) (fun x => n + 1 - x) ?_ ?_ ?_ ?_ ?_
    · intro c hc; rw [Finset.mem_Icc] at hc ⊢; omega
    · intro c hc; rw [Finset.mem_Icc] at hc ⊢; omega
    · intro c hc; rw [Finset.mem_Icc] at hc; show n + 1 - (n + 1 - c) = c; omega
    · intro c hc; rw [Finset.mem_Icc] at hc; show n + 1 - (n + 1 - c) = c; omega
    · intro c hc; rw [Finset.mem_Icc] at hc
      show 2 ^ Nat.log 2 c = 2 ^ Nat.log 2 (n + 1 - (n + 1 - c))
      rw [show n + 1 - (n + 1 - c) = c by omega]
  rw [hre]
  apply Finset.sum_le_sum
  intro x hx
  rw [Finset.mem_Icc] at hx
  apply dep_pos_ge h x _ hx.1
  have := Nat.pow_log_le_self 2 (x := n + 1 - x) (by omega)
  omega

theorem total_core {n T : ℕ} (h : a n = some T) (k P L m q : ℕ) (hP : P = 2 ^ k)
    (hk : Nat.log 2 (n + 1) = k) (hn : n + 1 = P + L) (hq : P = q + L)
    (hm1 : 2 * m + 2 ≤ P) (hm2 : m + 1 ≤ q) :
    3 * (n : ℤ) + ((P : ℤ) ^ 2 - 1 + 3 * L * P) + 3 * (m * ((P : ℤ) - 1) - m * (m + 1))
      + 3 * (L : ℤ) ^ 2 ≤ 3 * T := by
  obtain ⟨-, hdep, -⟩ := a_spec h
  have hsum := sum_dep n T (by omega)
  rw [sum_Icc_neg_split, hdep] at hsum
  have hS := sum_pow_log n
  rw [hk, ← hP, hn] at hS
  have hpos := pos_sum_ge h
  have hneg : ∑ z ∈ Finset.Ico 1 (m + 1), dep T (-(z : ℤ)) + ∑ z ∈ Finset.Ico q P, dep T (-(z : ℤ))
      ≤ ∑ z ∈ Finset.Icc 1 n, dep T (-(z : ℤ)) := by
    rw [← Finset.sum_union]
    · apply Finset.sum_le_sum_of_subset
      intro z hz
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc] at hz ⊢
      omega
    · rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_Ico] at hz hz'
      omega
  have hb1 : (m : ℤ) * ((P : ℤ) - 1) - m * (m + 1)
      ≤ ((∑ z ∈ Finset.Ico 1 (m + 1), dep T (-(z : ℤ)) : ℕ) : ℤ) := by
    have hlin := sum_Ico_lin ((P : ℤ) - 1) 1 (m + 1) (by omega)
    calc (m : ℤ) * ((P : ℤ) - 1) - m * (m + 1)
        = ∑ z ∈ Finset.Ico 1 (m + 1), ((P : ℤ) - 1 - 2 * (z : ℤ)) := by
          rw [hlin]; push_cast; ring
      _ ≤ _ := by
          rw [Nat.cast_sum]
          apply Finset.sum_le_sum
          intro z hz
          rw [Finset.mem_Ico] at hz
          have := dep_neg_ge h z k (by rw [← hP]; omega) (by rw [← hP]; omega)
          rw [← hP] at this
          omega
  have hb2 : (L : ℤ) ^ 2 ≤ ((∑ z ∈ Finset.Ico q P, dep T (-(z : ℤ)) : ℕ) : ℤ) := by
    have hlin := sum_Ico_lin (2 * (P : ℤ) - 1) q P (by omega)
    have hqZ : (P : ℤ) = q + L := by exact_mod_cast hq
    calc (L : ℤ) ^ 2
        = ∑ z ∈ Finset.Ico q P, (2 * (P : ℤ) - 1 - 2 * (z : ℤ)) := by
          rw [hlin, hqZ]; ring
      _ ≤ _ := by
          rw [Nat.cast_sum]
          apply Finset.sum_le_sum
          intro z hz
          rw [Finset.mem_Ico] at hz
          have := dep_neg_ge h z (k + 1) (by rw [pow_succ, ← hP]; omega)
            (by rw [pow_succ, ← hP]; omega)
          rw [pow_succ, ← hP] at this
          omega
  zify at hsum hS hpos hneg
  push_cast at hb1 hb2
  nlinarith

theorem total_ge {n T : ℕ} (h : a n = some T) (hn : 1 ≤ n) : 4 * n ^ 2 + 8 * n ≤ 7 * T := by
  obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 (n + 1) = k := ⟨_, rfl⟩
  have h1 := Nat.pow_log_le_self 2 (x := n + 1) (by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by omega) (n + 1)
  rw [hk] at h1 h2
  have hk1 : 1 ≤ k := by rw [← hk]; exact Nat.log_pos (by omega) (by omega)
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ k := ⟨_, rfl⟩
  have hPH : ∃ H, P = 2 * H ∧ 1 ≤ H := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨2 ^ j, by rw [hP, pow_succ]; ring, Nat.one_le_two_pow⟩
  obtain ⟨H, hH, hH1⟩ := hPH
  rw [← hP] at h1
  rw [pow_succ, ← hP] at h2
  obtain ⟨L, hL⟩ : ∃ L, n + 1 = P + L := ⟨n + 1 - P, by omega⟩
  have hnZ : (n : ℤ) = P + L - 1 := by omega
  zify
  rcases Nat.lt_or_ge P (2 * L) with hc | hc
  · obtain ⟨m, hm⟩ : ∃ m, P = L + m + 1 := ⟨P - L - 1, by omega⟩
    have core := total_core h k P L m (m + 1) hP hk hL (by omega) (by omega) (by omega)
    have hPZ : (P : ℤ) = L + m + 1 := by exact_mod_cast hm
    have hLm : (0 : ℤ) ≤ (L : ℤ) - m - 1 := by omega
    have hm0 : (0 : ℤ) ≤ (m : ℤ) + 1 := by omega
    rw [hnZ, hPZ] at core ⊢
    nlinarith [mul_nonneg hLm hm0, sq_nonneg ((L : ℤ) + m + 1)]
  · obtain ⟨m, hm⟩ : ∃ m, H = m + 1 := ⟨H - 1, by omega⟩
    have core := total_core h k P L m (P - L) hP hk hL (by omega) (by omega) (by omega)
    have hPZ : (P : ℤ) = 2 * m + 2 := by omega
    rw [hnZ, hPZ] at core ⊢
    nlinarith [sq_nonneg ((m : ℤ) + 1 - 3 * L)]

/-- The `n`-th return happens within `n (n + 1)` jumps (Ferudun's upper bound), so `a n` is
defined; this is the first half of the open statement `return_time_lower_bound`. -/
theorem return_time_exists : ∀ n : ℕ, ∃ t : ℕ, a n = some t ∧ t ≤ n * (n + 1) := by
  intro n
  obtain ⟨t, ht⟩ := a_isSome n
  exact ⟨t, ht, (a_spec ht).2.2⟩

/-- Unconditional quadratic lower bound with constant `4/7`. -/
theorem return_time_quadratic_lower_bound :
    ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, a n = some t ∧ 4 * n ^ 2 + 8 * n ≤ 7 * t := by
  intro n hn
  obtain ⟨t, ht⟩ := a_isSome n
  exact ⟨t, ht, total_ge ht hn⟩

end OeisA399658
