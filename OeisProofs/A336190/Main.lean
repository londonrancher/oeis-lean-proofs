import OeisProofs.A336190.Basic

/-!
# OEIS A336033 and A336190: Sigrist's conjectures

`a` is OEIS A340488 (`a 1 = 0`, `a (n+1) = a n XOR y n`) and
`yA340488 n = #{m ∈ [1, n - 1] : a m = a n}` is its "y" sequence.

* `A336033_values`, `A336190_values`: the first 40 / 12 terms as listed in the OEIS.
* `y_eq_A336033`: the "y" sequence of A340488 is A336033 (Sigrist's "strong conjecture"
  on A336033 / A340488); `a_eq_xor`: `a n` is the XOR of the first `n - 1` terms of A336033.
* `A336190_exists`, `A336190_spec`: A336190 is well defined (every value occurs in A336033).
* `zeros_eq_A336190`: the `(j+1)`-th zero of A340488 is at index `A336190 j`
  (Sigrist's conjecture on A340488); `A336190_strictMono`.
* `A336190_pow_two`: `A336190 (2 ^ k) = lenQ k + 1`, and `A336190_formula`:
  `A336190 (2 ^ (k+1)) = A336190 (2 ^ k) + 10 · 4 ^ (k - 1)` for `k ≥ 1` (the A336190 formula).
* `A336033_fractal`: the fractal recurrence stated in the comments of A336033.
-/

namespace OeisA336190

open OeisA340488

/-! ## The first terms -/

/-- The first 40 terms of A336033, as listed in the OEIS. -/
theorem A336033_values : (List.range' 1 40).map A336033 =
    [0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 2, 3, 4, 0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 2, 3, 4,
     5, 3, 3, 4, 3, 3, 4, 5, 6, 4] := by
  rw [← build_eq]
  decide +kernel

/-! ## A336033 is the "y" sequence of A340488 -/

/-- The "y" sequence of A340488: `y n` is the number of `m ∈ [1, n - 1]` with `a m = a n`, so
that `a (n + 1) = a n XOR y n` (`a_rec`). -/
def yA340488 (n : ℕ) : ℕ := ((List.range' 1 (n - 1)).map a).count (a n)

theorem a_succ_eq (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = a n ^^^ yA340488 n := a_rec n hn

/-- **Sigrist's conjecture (A336033 / A340488).** The "y" values of A340488 are A336033. -/
theorem y_eq_A336033 (n : ℕ) (hn : 1 ≤ n) : yA340488 n = A336033 n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [yA340488, Nat.add_sub_cancel, count_eq_dep, a_eq_pos, A336033_eq_dep]

/-- `a n` (A340488) is the XOR of the first `n - 1` terms of A336033. -/
theorem a_eq_xor (n : ℕ) (hn : 1 ≤ n) : a n = xorL ((List.range' 1 (n - 1)).map A336033) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← build_eq, a_eq_pos, ← xor_build_eq_pos]
  rfl

/-! ## A336190 and the zeros of A340488 -/

/-- Characterisation of `A336190 j` as a least element. -/
theorem A336190_eq_of (j v : ℕ) (hv1 : 1 ≤ v) (hv : A336033 v = j)
    (hmin : ∀ k, 1 ≤ k → A336033 k = j → v ≤ k) : A336190 j = v :=
  le_antisymm (Nat.sInf_le ⟨hv1, hv⟩)
    (le_csInf ⟨v, hv1, hv⟩ (fun k hk => hmin k hk.1 hk.2))

/-- If the A340488 walk is at `0` at time `t₀` with exactly `j` earlier visits to `0`, then
`A336190 j = t₀ + 1`: the first time some value is visited for the `(j+1)`-th time is this
visit of `0` (by Sloane's inequality `sloane_le`). -/
theorem A336190_eq_of_zero (t₀ j : ℕ) (hp : pos t₀ = 0) (hd : dep t₀ 0 = j) :
    A336190 j = t₀ + 1 := by
  apply A336190_eq_of j (t₀ + 1) (by omega) (by rw [A336033_eq_dep, hp, hd])
  intro k hk hkj
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  rw [A336033_eq_dep] at hkj
  -- `0` has more than `j` departures at time `t + 1`
  have hlt : j < dep (t + 1) 0 := by
    by_cases h0 : pos t = 0
    · rw [dep_succ, h0, ← h0, hkj]; simp
    · have := sloane_le (t + 1) (pos t)
      rw [count_eq_dep, count_eq_dep, dep_succ] at this
      simp only [ite_true] at this
      omega
  obtain ⟨s, hs, hs0, hsj⟩ := exists_occ 0 j (t + 1) hlt
  by_contra hcon
  have h1 := dep_mono (s + 1) (t₀ - (s + 1)) 0
  rw [show s + 1 + (t₀ - (s + 1)) = t₀ by omega, dep_succ, hs0, hsj, hd] at h1
  simp at h1

/-- **A336190 is well defined**: every value occurs in A336033. -/
theorem A336190_exists (n : ℕ) : ∃ k, 1 ≤ k ∧ A336033 k = n := by
  obtain ⟨t, h1, h2⟩ := exists_kth (n + 1) 0 (by omega)
  exact ⟨t + 1, by omega, by rw [A336033_eq_dep, h1, h2, Nat.add_sub_cancel]⟩

theorem A336190_spec (n : ℕ) :
    1 ≤ A336190 n ∧ A336033 (A336190 n) = n ∧
      ∀ k, 1 ≤ k → k < A336190 n → A336033 k ≠ n := by
  have hne : ({k | 1 ≤ k ∧ A336033 k = n} : Set ℕ).Nonempty := A336190_exists n
  have hmem := Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2, fun k hk hlt heq => ?_⟩
  exact absurd (Nat.sInf_le (show k ∈ {k | 1 ≤ k ∧ A336033 k = n} from ⟨hk, heq⟩)) (by
    unfold A336190 at hlt; omega)

/-- `A336190 j` is the index of the `(j+1)`-th occurrence of `0` in A340488 (in the notation
of `OeisProofs.A340488_Sigrist`). -/
theorem A336190_eq_b (j : ℕ) : A336190 j = b (j + 1) 0 := by
  obtain ⟨t, h1, h2⟩ := exists_kth (j + 1) 0 (by omega)
  rw [Nat.add_sub_cancel] at h2
  rw [A336190_eq_of_zero t j h1 h2, b_eq t 0 j ⟨h1, h2⟩]

/-- **Sigrist's conjecture (A340488).** The positions of the `0`'s of A340488 are given by
A336190: for every `j ≥ 0`, the `(j+1)`-th index `i ≥ 1` with `a i = 0` is `A336190 j`. -/
theorem zeros_eq_A336190 (j : ℕ) : Nat.nth (fun i => 1 ≤ i ∧ a i = 0) j = A336190 j := by
  rw [A336190_eq_b]
  rfl

/-- A336190 is strictly increasing (stated in the comments of A336190). -/
theorem A336190_strictMono : StrictMono A336190 := by
  intro i j hij
  obtain ⟨s, hs1, hs2⟩ := exists_kth (i + 1) 0 (by omega)
  obtain ⟨t, ht1, ht2⟩ := exists_kth (j + 1) 0 (by omega)
  rw [Nat.add_sub_cancel] at hs2 ht2
  rw [A336190_eq_of_zero s i hs1 hs2, A336190_eq_of_zero t j ht1 ht2]
  by_contra hc
  have := dep_mono t (s - t) 0
  rw [show t + (s - t) = s by omega] at this
  omega

/-- The first 12 terms of A336190, as listed in the OEIS. -/
theorem A336190_values : (List.range 12).map A336190 =
    [1, 2, 5, 11, 15, 31, 39, 47, 55, 111, 119, 143] := by
  have e : ∀ j t, pos t = 0 ∧ dep t 0 = j → A336190 j = t + 1 :=
    fun j t h => A336190_eq_of_zero t j h.1 h.2
  rw [show List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] from rfl]
  simp only [List.map_cons, List.map_nil]
  rw [e 0 0 (by decide +kernel), e 1 1 (by decide +kernel), e 2 4 (by decide +kernel),
    e 3 10 (by decide +kernel), e 4 14 (by decide +kernel), e 5 30 (by decide +kernel),
    e 6 38 (by decide +kernel), e 7 46 (by decide +kernel), e 8 54 (by decide +kernel),
    e 9 110 (by decide +kernel), e 10 118 (by decide +kernel), e 11 142 (by decide +kernel)]

/-! ## The A336190 formula -/

/-- `A336190 (2 ^ k) = lenQ k + 1` (`= 2, 5, 15, 55, 215, …`): the walk returns to `0` at
the end of block `k` with exactly `2 ^ k` earlier visits to `0`. -/
theorem A336190_pow_two (k : ℕ) : A336190 (2 ^ k) = lenQ k + 1 := by
  obtain ⟨p, d, -, -⟩ := start k
  rw [Nat.zero_add] at p
  have d0 := d 0 (by positivity)
  rw [Nat.zero_xor, Nat.zero_add, Cp_zero] at d0
  exact A336190_eq_of_zero (lenQ k) (2 ^ k) p d0

/-- Closed form: `3 · A336190 (2 ^ k) = 5 + 10 · 4 ^ (k - 1)` for `k ≥ 1`. -/
theorem A336190_pow_two_closed (k : ℕ) (hk : 1 ≤ k) :
    3 * A336190 (2 ^ k) = 5 + 10 * 4 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [A336190_pow_two, Nat.add_sub_cancel]
  have := lenQ_closed j
  omega

/-- **The A336190 formula** ("apparently, a(2^(k+1)) = a(2^k) + A002066(k-1) for k > 0",
`A002066(n) = 10 · 4 ^ n`). -/
theorem A336190_formula (k : ℕ) (hk : 1 ≤ k) :
    A336190 (2 ^ (k + 1)) = A336190 (2 ^ k) + 10 * 4 ^ (k - 1) := by
  have h1 := A336190_pow_two_closed k hk
  have h2 := A336190_pow_two_closed (k + 1) (by omega)
  rw [Nat.add_sub_cancel] at h2
  have e : (4 : ℕ) ^ k = 4 * 4 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

/-! ## The fractal recurrence of A336033 -/

/-- **Fractal structure of A336033** (comment on the OEIS page): when `A336033 m = 2 ^ k` for
the first time, `A336033 (m + i) = A336033 i` for `i = 1, …, m`, and
`A336033 (2 m + 1) = 1 + A336033 m`. -/
theorem A336033_fractal (k m : ℕ) (hm1 : 1 ≤ m) (hm : A336033 m = 2 ^ k)
    (hfirst : ∀ m', 1 ≤ m' → m' < m → A336033 m' ≠ 2 ^ k) :
    (∀ i, 1 ≤ i → i ≤ m → A336033 (m + i) = A336033 i) ∧
      A336033 (2 * m + 1) = 1 + A336033 m := by
  have hmQ : m = lenQ k + 1 := by
    rw [← A336190_pow_two]
    symm
    apply A336190_eq_of _ m hm1 hm
    intro k' hk' hk'2
    by_contra hc
    exact hfirst k' hk' (by omega) hk'2
  subst hmQ
  obtain ⟨hbv, -, -⟩ := block_values k
  have hpos : ∀ n, n ≤ lenQ k → pos n < 2 ^ k := fun n hn => by
    have := hbv (n + 1) (by omega) (by omega); rwa [a_eq_pos] at this
  have sc := second_copy k
  obtain ⟨p, d, -, -⟩ := start k
  rw [Nat.zero_add] at p
  have d0 := d 0 (by positivity)
  rw [Nat.zero_xor, Nat.zero_add, Cp_zero] at d0
  refine ⟨fun i hi1 hi2 => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    obtain ⟨p2, d2⟩ := sc n (by omega)
    rw [show lenQ k + 1 + (n + 1) = (lenQ k + 1 + n) + 1 by ring, A336033_eq_dep,
      A336033_eq_dep, p2, d2 _ (hpos n (by omega))]
  · obtain ⟨p2, d2⟩ := sc (lenQ k) le_rfl
    rw [p] at p2
    rw [Nat.xor_zero] at p2
    have dK := d2 0 (by positivity)
    rw [Nat.xor_zero, d0] at dK
    -- the walk returns to 0 at time 2 lenQ k + 2
    have hq : pos (lenQ k + 1 + lenQ k + 1) = 0 := by
      rw [pos_succ, p2, dK, Nat.xor_self]
    -- 0 is not visited during the second copy
    have hfr : dep (lenQ k + 1 + lenQ k) 0 = dep (lenQ k + 1) 0 := by
      apply frozenB (o := 2 ^ k) (k := k)
      · intro i hi
        obtain ⟨p3, -⟩ := sc i (by omega)
        rw [p3, Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        exact hpos i (by omega)
      · rw [Nat.zero_xor]
    have hne : pos (lenQ k + 1 + lenQ k) ≠ 0 := by rw [p2]; positivity
    rw [show 2 * (lenQ k + 1) + 1 = (lenQ k + 1 + lenQ k + 1) + 1 by ring, A336033_eq_dep, hq,
      dep_succ, ite_eq_right_iff.mpr (fun h' => absurd h' hne), Nat.add_zero, hfr, dep_succ, p, d0, A336033_eq_dep, p, d0]
    simp only [ite_true]
    ring

end OeisA336190
