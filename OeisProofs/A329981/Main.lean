import OeisProofs.A329981.Seg
import Mathlib.Data.Nat.Nth

/-!
# OEIS A329981: closed form, zero positions, and every value infinitely often

From `n = 3` on the sequence splits into segments `Q(m), R(m), P(m)` (`m = 1, 2, …`), each
beginning with a zero:

* `Q(m) = 0, (m + j, m - 2 - 2 j) × 3 for j = 0, 1, … while m - 2 - 2 j ≥ 1, then m + J + 1`;
* `R(m) = 0, (m + j, m - 1 - 2 j) × 3 for j = 0, 1, … while m - 1 - 2 j ≥ 1, then m + J + 1`;
* `P(m) = 0, m, m, m, m, (m + j, m - 2 j) × 3 for j = 1, 2, … while m - 2 j ≥ 1, then m + J + 1`.

Their lengths are `2 + 6 ⌊(m-1)/2⌋`, `2 + 6 ⌊m/2⌋`, `6 ⌊(m+1)/2⌋` and they start at
`n = qStart m`, `rStart m`, `pStart m` (explicit quadratics).  The zeros of the sequence are
exactly `n = 1, 2` and the segment starts.
-/

namespace OeisA329981

/-! ## Elementary facts about segment lengths and start times -/

theorem two_le_L (s : ℕ) (hs : 3 ≤ s) : 2 ≤ L s := by
  have := j0_le_J s hs; unfold L; omega

theorem T_lt_succ (k : ℕ) : T k < T (k + 1) := by
  show T k < T k + L (k + 3)
  have := two_le_L (k + 3) (by omega); omega

theorem T_ge (k : ℕ) : k + 2 ≤ T k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => have := T_lt_succ k; omega

theorem T_strictMono : StrictMono T := strictMono_nat_of_lt_succ T_lt_succ

theorem L_add_six (s : ℕ) (hs : 3 ≤ s) : L (s + 6) = L s + 6 := by
  unfold L J j0; split_ifs <;> omega

/-! ## Values inside segments and the zeros -/

theorem pos_T (k i : ℕ) (hi : i < L (k + 3)) : pos (T k + i) = segVal (k + 3) i :=
  pos_seg (k + 3) (T k) (by omega) (Inv_T k) i hi

theorem segVal_pos (s i : ℕ) (hs : 3 ≤ s) (h0 : 0 < i) (hi : i < L s) : 0 < segVal s i := by
  unfold segVal L J j0 at *
  split_ifs at * <;> fin_arith

/-- Every time `t ≥ 2` lies in some segment. -/
theorem locate (t : ℕ) (ht : 2 ≤ t) : ∃ k, T k ≤ t ∧ t < T (k + 1) := by
  have hex : ∃ k, t < T (k + 1) := ⟨t, by have := T_ge (t + 1); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | k
  · exact ht
  · have := Nat.find_min hex (show k < Nat.find hex by omega)
    omega

theorem pos_eq_zero_iff (t : ℕ) : pos t = 0 ↔ t < 2 ∨ ∃ k, T k = t := by
  constructor
  · intro h
    by_contra hc
    simp only [not_or, not_exists, not_lt] at hc
    obtain ⟨k, hk1, hk2⟩ := locate t hc.1
    have hi : t - T k < L (k + 3) := by
      have : T (k + 1) = T k + L (k + 3) := rfl
      omega
    have hpos := segVal_pos (k + 3) (t - T k) (by omega)
      (by have := hc.2 k; omega) hi
    rw [← pos_T k (t - T k) hi, show T k + (t - T k) = t by omega, h] at hpos
    exact lt_irrefl 0 hpos
  · rintro (h | ⟨k, rfl⟩)
    · interval_cases t <;> rfl
    · have := (Inv_T k).1; exact this

/-! ## Explicit segment start positions -/

/-- Start of segment `Q(m)` (an index `n` of the OEIS sequence). -/
def qStart (m : ℕ) : ℕ := (9 * m ^ 2 + 7 + (if m % 2 = 0 then 3 else 0) - 10 * m) / 2
/-- Start of segment `R(m)`. -/
def rStart (m : ℕ) : ℕ := (9 * m ^ 2 + 5 - (if m % 2 = 0 then 3 else 0) - 4 * m) / 2
/-- Start of segment `P(m)`. -/
def pStart (m : ℕ) : ℕ := (9 * m ^ 2 + 2 * m + 3 + (if m % 2 = 0 then 3 else 0)) / 2

/-- Length of `Q(m)`. -/
def qLen (m : ℕ) : ℕ := 2 + 6 * ((m - 1) / 2)
/-- Length of `R(m)`. -/
def rLen (m : ℕ) : ℕ := 2 + 6 * (m / 2)
/-- Length of `P(m)`. -/
def pLen (m : ℕ) : ℕ := 6 * ((m + 1) / 2)

theorem L_q (n : ℕ) : L (3 * n + 3) = qLen (n + 1) := by
  unfold L J j0 qLen; split_ifs <;> omega
theorem L_r (n : ℕ) : L (3 * n + 4) = rLen (n + 1) := by
  unfold L J j0 rLen; split_ifs <;> omega
theorem L_p (n : ℕ) : L (3 * n + 5) = pLen (n + 1) := by
  unfold L J j0 pLen; split_ifs <;> omega

theorem T_three_mul (n : ℕ) :
    2 * (T (3 * n) + 1) + 10 * (n + 1) =
      9 * (n + 1) ^ 2 + 7 + (if (n + 1) % 2 = 0 then 3 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : T (3 * (n + 1)) = T (3 * n) + L (3 * n + 3) + L (3 * n + 4) + L (3 * n + 5) := by
      rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring]
      show T (3 * n + 1 + 1) + L (3 * n + 2 + 3) = _
      show T (3 * n + 1) + L (3 * n + 1 + 3) + L (3 * n + 2 + 3) = _
      show T (3 * n) + L (3 * n + 3) + L (3 * n + 1 + 3) + L (3 * n + 2 + 3) = _
      rfl
    rw [e, L_q, L_r, L_p]
    unfold qLen rLen pLen
    have hsq : (n + 1 + 1) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 := by ring
    rw [hsq]
    generalize (n + 1) ^ 2 = Q at *
    split_ifs at * <;> omega

theorem T_q (n : ℕ) : T (3 * n) + 1 = qStart (n + 1) := by
  have h := T_three_mul n
  unfold qStart
  generalize (n + 1) ^ 2 = Q at *
  split_ifs at * <;> omega

theorem T_r (n : ℕ) : T (3 * n + 1) + 1 = rStart (n + 1) := by
  have h := T_three_mul n
  have e : T (3 * n + 1) = T (3 * n) + L (3 * n + 3) := rfl
  rw [e, L_q]
  unfold rStart qLen
  generalize (n + 1) ^ 2 = Q at *
  split_ifs at * <;> omega

theorem T_p (n : ℕ) : T (3 * n + 2) + 1 = pStart (n + 1) := by
  have h := T_three_mul n
  have e : T (3 * n + 2) = T (3 * n) + L (3 * n + 3) + L (3 * n + 4) := rfl
  rw [e, L_q, L_r]
  unfold pStart qLen rLen
  generalize (n + 1) ^ 2 = Q at *
  split_ifs at * <;> omega

/-- Segments tile the sequence. -/
theorem qStart_add_qLen (m : ℕ) (hm : 1 ≤ m) : qStart m + qLen m = rStart m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [← T_q, ← T_r, ← L_q]
  have e : T (3 * n + 1) = T (3 * n) + L (3 * n + 3) := rfl
  omega

theorem rStart_add_rLen (m : ℕ) (hm : 1 ≤ m) : rStart m + rLen m = pStart m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [← T_r, ← T_p, ← L_r]
  have e : T (3 * n + 2) = T (3 * n + 1) + L (3 * n + 4) := rfl
  omega

theorem pStart_add_pLen (m : ℕ) (hm : 1 ≤ m) : pStart m + pLen m = qStart (m + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [← T_p, ← T_q, ← L_p, show 3 * (n + 1) = 3 * n + 2 + 1 by ring]
  have e : T (3 * n + 2 + 1) = T (3 * n + 2) + L (3 * n + 5) := rfl
  omega

/-! ## The closed form of the segments -/

/-- The `i`-th term (`i = 0` is the zero) of `Q(m)`. -/
def qVal (m i : ℕ) : ℕ :=
  if i = 0 then 0
  else if (i - 1) % 6 % 2 = 0 then m + (i - 1) / 6 else m - 2 - 2 * ((i - 1) / 6)

/-- The `i`-th term of `R(m)`. -/
def rVal (m i : ℕ) : ℕ :=
  if i = 0 then 0
  else if (i - 1) % 6 % 2 = 0 then m + (i - 1) / 6 else m - 1 - 2 * ((i - 1) / 6)

/-- The `i`-th term of `P(m)` (offsets `1, …, 4` give `m`). -/
def pVal (m i : ℕ) : ℕ :=
  if i = 0 then 0
  else if (i + 1) % 6 % 2 = 0 then m + (i + 1) / 6 else m - 2 * ((i + 1) / 6)

theorem a_T (k i : ℕ) (hi : i < L (k + 3)) : a (T k + 1 + i) = segVal (k + 3) i := by
  rw [show T k + 1 + i = (T k + i) + 1 by ring, a_eq_pos, pos_T k i hi]

/-- **Closed form of `Q(m)`**, `m ≥ 1`. -/
theorem a_Q (m i : ℕ) (hm : 1 ≤ m) (hi : i < qLen m) : a (qStart m + i) = qVal m i := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [← T_q, a_T (3 * n) i (by rw [show 3 * n + 3 = 3 * n + 3 from rfl, L_q]; exact hi)]
  unfold segVal qVal j0 qLen at *
  split_ifs at * <;> fin_arith

/-- **Closed form of `R(m)`**, `m ≥ 1`. -/
theorem a_R (m i : ℕ) (hm : 1 ≤ m) (hi : i < rLen m) : a (rStart m + i) = rVal m i := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [← T_r, a_T (3 * n + 1) i (by rw [show 3 * n + 1 + 3 = 3 * n + 4 by ring, L_r]; exact hi)]
  unfold segVal rVal j0 rLen at *
  split_ifs at * <;> fin_arith

/-- **Closed form of `P(m)`**, `m ≥ 1`. -/
theorem a_P (m i : ℕ) (hm : 1 ≤ m) (hi : i < pLen m) : a (pStart m + i) = pVal m i := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [← T_p, a_T (3 * n + 2) i (by rw [show 3 * n + 2 + 3 = 3 * n + 5 by ring, L_p]; exact hi)]
  unfold segVal pVal j0 pLen at *
  split_ifs at * <;> fin_arith

/-- The zeros of the sequence: `n = 1, 2` and the starts of the segments. -/
theorem a_eq_zero_iff (n : ℕ) (hn : 1 ≤ n) :
    a n = 0 ↔ n = 1 ∨ n = 2 ∨ ∃ m, 1 ≤ m ∧ (n = qStart m ∨ n = rStart m ∨ n = pStart m) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [a_eq_pos, pos_eq_zero_iff]
  constructor
  · rintro (h | ⟨k, rfl⟩)
    · omega
    · right; right
      obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ k = 3 * q + r := ⟨k / 3, k % 3, by omega, by omega⟩
      refine ⟨q + 1, by omega, ?_⟩
      interval_cases r
      · left; exact T_q q
      · right; left; exact T_r q
      · right; right; exact T_p q
  · rintro (h | h | ⟨m, hm, h⟩)
    · left; omega
    · left; omega
    · right
      obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      rcases h with h | h | h
      · exact ⟨3 * q, by rw [← T_q] at h; omega⟩
      · exact ⟨3 * q + 1, by rw [← T_r] at h; omega⟩
      · exact ⟨3 * q + 2, by rw [← T_p] at h; omega⟩

/-! ## Positions of the zeros -/

/-- The predicate "`n ≥ 1` and `a n = 0`". -/
def IsZero (n : ℕ) : Prop := 0 < n ∧ a n = 0

/-- `zeroPos i` is the position of the `i`-th zero (`i ≥ 1`) of the sequence. -/
noncomputable def zeroPos (i : ℕ) : ℕ := Nat.nth IsZero (i - 1)

/-- Explicit enumeration of the zeros (0-indexed). -/
def Z : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k + 2 => T k + 1

theorem Z_strictMono : StrictMono Z := by
  apply strictMono_nat_of_lt_succ
  intro k
  match k with
  | 0 => show 1 < 2; omega
  | 1 => show 2 < T 0 + 1; show 2 < 2 + 1; omega
  | k + 2 => show T k + 1 < T (k + 1) + 1; have := T_lt_succ k; omega

theorem isZero_iff (n : ℕ) : IsZero n ↔ ∃ k, Z k = n := by
  unfold IsZero
  constructor
  · rintro ⟨hn, h⟩
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    rw [a_eq_pos, pos_eq_zero_iff] at h
    rcases h with h | ⟨k, rfl⟩
    · interval_cases t
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · exact ⟨k + 2, rfl⟩
  · rintro ⟨k, rfl⟩
    match k with
    | 0 => exact ⟨by decide, rfl⟩
    | 1 => exact ⟨by decide, rfl⟩
    | k + 2 =>
      refine ⟨by show 0 < T k + 1; omega, ?_⟩
      show a (T k + 1) = 0
      rw [a_eq_pos]; exact (Inv_T k).1

theorem nth_isZero (k : ℕ) : Nat.nth IsZero k = Z k := by
  have hmaps : ∀ k, IsZero (Z k) := fun k => (isZero_iff _).2 ⟨k, rfl⟩
  have hinf : (Set.ofPred IsZero).Infinite :=
    (Set.infinite_range_of_injective Z_strictMono.injective).mono
      (by rintro _ ⟨k, rfl⟩; exact hmaps k)
  have hall : ∀ n : ℕ, ∀ hf : (Set.ofPred IsZero).Finite, n < hf.toFinset.card :=
    fun n hf => absurd hf hinf
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn Z ?_ ?_ ?_ (hall k)).symm
  · intro x hx
    obtain ⟨j, hj⟩ := (isZero_iff x).1 hx
    exact ⟨j, hall j, hj⟩
  · intro j _; exact hmaps j
  · intro a _ b _ h; exact Z_strictMono h

theorem zeroPos_eq (i : ℕ) (_hi : 1 ≤ i) : zeroPos i = Z (i - 1) := nth_isZero _

theorem zeroPos_one : zeroPos 1 = 1 := zeroPos_eq 1 le_rfl
theorem zeroPos_two : zeroPos 2 = 2 := zeroPos_eq 2 (by norm_num)

/-- For `i ≥ 3` the `i`-th zero starts segment `i`. -/
theorem zeroPos_seg (k : ℕ) : zeroPos (k + 3) = T k + 1 := zeroPos_eq (k + 3) (by omega)

/-- **Explicit formula for the zero positions**: `z(3m) = qStart m`, `z(3m+1) = rStart m`,
`z(3m+2) = pStart m` for `m ≥ 1`, together with `z(1) = 1`, `z(2) = 2`. -/
theorem zeroPos_formula (m : ℕ) (hm : 1 ≤ m) :
    zeroPos (3 * m) = qStart m ∧ zeroPos (3 * m + 1) = rStart m ∧
      zeroPos (3 * m + 2) = pStart m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show 3 * (n + 1) = 3 * n + 3 by ring, zeroPos_seg, T_q]
  · rw [show 3 * (n + 1) + 1 = (3 * n + 1) + 3 by ring, zeroPos_seg, T_r]
  · rw [show 3 * (n + 1) + 2 = (3 * n + 2) + 3 by ring, zeroPos_seg, T_p]

/-- The second difference of the zero positions. -/
noncomputable def d2 (i : ℕ) : ℤ :=
  (zeroPos (i + 2) : ℤ) - 2 * zeroPos (i + 1) + zeroPos i

theorem d2_eq_L (i : ℕ) (hi : 3 ≤ i) : d2 i = (L (i + 1) : ℤ) - L i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by omega⟩
  unfold d2
  rw [show k + 3 + 2 = (k + 2) + 3 by ring, show k + 3 + 1 = (k + 1) + 3 by ring,
    zeroPos_seg, zeroPos_seg, zeroPos_seg]
  have e1 : T (k + 1) = T k + L (k + 3) := rfl
  have e2 : T (k + 2) = T (k + 1) + L (k + 1 + 3) := rfl
  rw [e2, e1, show k + 1 + 3 = k + 3 + 1 by ring]
  push_cast
  ring

/-- **The OEIS conjecture**: the second difference of the positions of the zeros is
eventually `6`-periodic, from `i = 3` on. -/
theorem zeroPos_second_diff_periodic (i : ℕ) (hi : 3 ≤ i) :
    (zeroPos (i + 8) : ℤ) - 2 * zeroPos (i + 7) + zeroPos (i + 6) =
      (zeroPos (i + 2) : ℤ) - 2 * zeroPos (i + 1) + zeroPos i := by
  have h1 := d2_eq_L (i + 6) (by omega)
  have h2 := d2_eq_L i hi
  unfold d2 at h1 h2
  rw [show i + 6 + 2 = i + 8 by ring, show i + 6 + 1 = i + 7 by ring] at h1
  rw [h1, h2, show i + 7 = (i + 1) + 6 by ring, L_add_six (i + 1) (by omega),
    L_add_six i hi]
  push_cast
  ring

/-- `i = 3` is optimal: the periodicity fails at `i = 2`. -/
theorem zeroPos_second_diff_not_periodic_two :
    (zeroPos (2 + 8) : ℤ) - 2 * zeroPos (2 + 7) + zeroPos (2 + 6) ≠
      (zeroPos (2 + 2) : ℤ) - 2 * zeroPos (2 + 1) + zeroPos 2 := by
  rw [zeroPos_seg 7, zeroPos_seg 6, zeroPos_seg 5, zeroPos_seg 1, zeroPos_seg 0, zeroPos_two]
  decide

/-- The second differences explicitly: from `i = 3` on they run through
`0, 4, -4, 6, -2, 2` periodically. -/
theorem d2_explicit (i : ℕ) (hi : 3 ≤ i) :
    d2 i = [0, 4, -4, 6, -2, 2].getD ((i - 3) % 6) 0 := by
  rw [d2_eq_L i hi]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ i = 6 * q + r + 3 :=
    ⟨(i - 3) / 6, (i - 3) % 6, by omega, by omega⟩
  clear hi
  rw [show (6 * q + r + 3 - 3) % 6 = r by omega]
  have hL : ∀ x : ℕ, L (6 * q + x + 3) = L (x + 3) + 6 * q := by
    intro x
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 6 * (q + 1) + x + 3 = (6 * q + x + 3) + 6 by ring, L_add_six _ (by omega), ih]
      ring
  have key : (L (r + 4) : ℤ) - L (r + 3) = [0, 4, -4, 6, -2, 2].getD r 0 := by
    interval_cases r <;> decide
  rw [show 6 * q + r + 3 + 1 = 6 * q + (r + 1) + 3 by ring, hL (r + 1), hL r,
    show r + 1 + 3 = r + 4 by ring]
  push_cast
  linarith

/-! ## Every value appears infinitely often -/

theorem exists_value_gt (v N : ℕ) : ∃ n, N < n ∧ a n = v := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · refine ⟨T N + 1, by have := T_ge N; omega, ?_⟩
    rw [a_eq_pos]; exact (Inv_T N).1
  · -- in `Q(m)` with `m = v + 2 + 2 N`, block `j = N` has small value `v`
    set m := v + 2 + 2 * N with hm
    have hi : 2 + 6 * N < qLen m := by unfold qLen; omega
    refine ⟨qStart m + (2 + 6 * N), ?_, ?_⟩
    · have := T_ge (3 * (m - 1))
      have h := T_q (m - 1)
      rw [show m - 1 + 1 = m by omega] at h
      omega
    · rw [a_Q m _ (by omega) hi]
      unfold qVal
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      omega

/-- **Every nonnegative integer appears infinitely many times.** -/
theorem infinitely_often (v N : ℕ) : ∃ n > N, a n = v := exists_value_gt v N

end OeisA329981
