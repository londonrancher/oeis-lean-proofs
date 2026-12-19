import OeisProofs.A337835.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Round

/-!
# OEIS A337835: exact closed form and the `A000194` envelope

Block `b + 1` (`b ≥ 0`) consists of the jump times `t = b (b + 1) + p`, `0 ≤ p < 2 (b + 1)`.
With `m = b + 1`, the position at offset `p` is `0` for `p = 0`, `m` for odd `p` and
`-(m - p / 2)` for even `p ≥ 2`.  The proof is an induction over `(b, p)` carrying the exact
visit counts `D b p x` of every site `x`.
-/

namespace OeisA337835

/-- Closed form of the position at offset `p` of block `b + 1`. -/
def f (b p : ℕ) : ℤ :=
  if p = 0 then 0 else if p % 2 = 1 then (b : ℤ) + 1 else -((b : ℤ) + 1 - ((p / 2 : ℕ) : ℤ))

/-- Closed form of the number of earlier visits to `x` at offset `p` of block `b + 1`. -/
def D (b p : ℕ) (x : ℤ) : ℤ :=
  if x = 0 then (if p = 0 then (b : ℤ) else (b : ℤ) + 1)
  else if 0 < x ∧ x < (b : ℤ) + 1 then x
  else if x = (b : ℤ) + 1 then ((p / 2 : ℕ) : ℤ)
  else if -((b : ℤ) + 1) < x ∧ x < 0 then
    (if (b : ℤ) + 1 - (((p - 1) / 2 : ℕ) : ℤ) ≤ -x then (b : ℤ) + 1 + x else (b : ℤ) + x)
  else 0

/-- Position step inside a block. -/
theorem f_step_in (b p : ℕ) (hp : p + 1 < 2 * (b + 1)) :
    D b p (f b p) + 1 - f b p = f b (p + 1) := by
  unfold D f
  split_ifs <;> first | contradiction | omega

/-- Position step at the end of a block. -/
theorem f_step_end (b : ℕ) :
    D b (2 * b + 1) (f b (2 * b + 1)) + 1 - f b (2 * b + 1) = f (b + 1) 0 := by
  unfold D f
  split_ifs <;> first | contradiction | omega

/-- Count update inside a block. -/
theorem D_step_in (b p : ℕ) (hp : p + 1 < 2 * (b + 1)) (x : ℤ) :
    D b p x + (if f b p = x then 1 else 0) = D b (p + 1) x := by
  unfold D f
  split_ifs <;> first | contradiction | omega

/-- Count update at the end of a block. -/
theorem D_step_end (b : ℕ) (x : ℤ) :
    D b (2 * b + 1) x + (if f b (2 * b + 1) = x then 1 else 0) = D (b + 1) 0 x := by
  unfold D f
  split_ifs <;> first | contradiction | omega


/-! ## The induction over blocks -/

/-- The invariant at offset `p` of block `b + 1`: position and all visit counts. -/
def Inv (b p : ℕ) : Prop :=
  pos (b * (b + 1) + p) = f b p ∧ ∀ x : ℤ, (dep (b * (b + 1) + p) x : ℤ) = D b p x

theorem inv_succ_time {t : ℕ} {y : ℤ} {E : ℤ → ℤ} (hp : pos t = y)
    (hd : ∀ x : ℤ, (dep t x : ℤ) = E x) :
    pos (t + 1) = E y + 1 - y ∧
      ∀ x : ℤ, (dep (t + 1) x : ℤ) = E x + (if y = x then 1 else 0) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [pos_succ, hp]
    push_cast
    rw [hd]
  · rw [dep_succ, hp]
    push_cast
    rw [hd]

theorem inv_step_in (b p : ℕ) (hp : p + 1 < 2 * (b + 1)) (h : Inv b p) : Inv b (p + 1) := by
  obtain ⟨h1, h2⟩ := inv_succ_time h.1 h.2
  refine ⟨?_, fun x => ?_⟩
  · show pos (b * (b + 1) + p + 1) = _
    rw [h1, f_step_in b p hp]
  · show (dep (b * (b + 1) + p + 1) x : ℤ) = _
    rw [h2, D_step_in b p hp]

theorem inv_step_end (b : ℕ) (h : Inv b (2 * b + 1)) : Inv (b + 1) 0 := by
  obtain ⟨h1, h2⟩ := inv_succ_time h.1 h.2
  have ht : (b + 1) * (b + 1 + 1) + 0 = b * (b + 1) + (2 * b + 1) + 1 := by ring
  refine ⟨?_, fun x => ?_⟩
  · rw [ht, h1, f_step_end b]
  · rw [ht, h2, D_step_end b]

theorem inv_zero_zero : Inv 0 0 := by
  refine ⟨rfl, fun x => ?_⟩
  show ((dep 0 x : ℕ) : ℤ) = _
  rw [dep_zero]
  unfold D
  split_ifs <;> first | contradiction | omega

theorem inv_block (b : ℕ) (h0 : Inv b 0) : ∀ p, p < 2 * (b + 1) → Inv b p := by
  intro p
  induction p with
  | zero => intro _; exact h0
  | succ p ih => intro hp; exact inv_step_in b p hp (ih (by omega))

theorem inv_start (b : ℕ) : Inv b 0 := by
  induction b with
  | zero => exact inv_zero_zero
  | succ b ih => exact inv_step_end b (inv_block b ih (2 * b + 1) (by omega))

/-- Closed form of the walk: position at time `b (b + 1) + p`. -/
theorem pos_block (b p : ℕ) (hp : p < 2 * (b + 1)) : pos (b * (b + 1) + p) = f b p :=
  (inv_block b (inv_start b) p hp).1

/-! ## The closed form in OEIS indexing -/

theorem block_start (m : ℕ) (hm : 1 ≤ m) : ∃ b, m = b + 1 ∧ m * m - m = b * (b + 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
  refine ⟨b, rfl, ?_⟩
  apply Nat.sub_eq_of_eq_add
  ring

/-- **Closed form.** The sequence is the concatenation of blocks
`B_m = 0, m, -(m-1), m, -(m-2), m, …, -1, m` (length `2m`), block `m` occupying
`n = m² - m + 1, …, m² + m`; `i` is the 0-based offset inside the block. -/
theorem a_block (m i : ℕ) (hm : 1 ≤ m) (hi : i < 2 * m) :
    a (m * m - m + i + 1) =
      (if i = 0 then 0 else if i % 2 = 1 then (m : ℤ) else -((m : ℤ) - i / 2)) := by
  obtain ⟨b, rfl, hb⟩ := block_start m hm
  rw [hb, a_eq_pos, pos_block b i (by omega)]
  unfold f
  push_cast
  split_ifs <;> omega

/-- Every `n` with `r² - r + 1 ≤ n ≤ r² + r` lies in block `r`. -/
theorem block_of (n r : ℕ) (h1 : r * r - r + 1 ≤ n) (h2 : n ≤ r * r + r) :
    1 ≤ r ∧ ∃ i, i < 2 * r ∧ n = r * r - r + i + 1 := by
  have hr : r ≤ r * r := Nat.le_mul_self r
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0; simp at h1 h2; omega
  · exact ⟨h0, n - (r * r - r + 1), by omega, by omega⟩

/-- Exact range of `a` on block `r`: `-(r - 1) ≤ a n ≤ r`. -/
theorem a_bounds (n r : ℕ) (h1 : r * r - r + 1 ≤ n) (h2 : n ≤ r * r + r) :
    -((r : ℤ) - 1) ≤ a n ∧ a n ≤ r := by
  obtain ⟨hr, i, hi, rfl⟩ := block_of n r h1 h2
  rw [a_block r i hr hi]
  split_ifs <;> omega

/-- **Envelope** (the OEIS "empirical observation"), with `r = A000194(n)` given by its
characterisation `r² - r + 1 ≤ n ≤ r² + r`. -/
theorem abs_a_le (n r : ℕ) (h1 : r * r - r + 1 ≤ n) (h2 : n ≤ r * r + r) : |a n| ≤ r := by
  obtain ⟨hl, hu⟩ := a_bounds n r h1 h2
  rw [abs_le]
  constructor <;> omega

/-! ## `A000194(n) = round (√n)` -/

/-- `round (√n)` is the unique `r` with `r² - r + 1 ≤ n ≤ r² + r` (this is `A000194`). -/
theorem round_sqrt_eq (n r : ℕ) (h1 : r * r - r + 1 ≤ n) (h2 : n ≤ r * r + r) :
    round (Real.sqrt n) = r := by
  obtain ⟨hr, -⟩ := block_of n r h1 h2
  have hrr : r ≤ r * r := Nat.le_mul_self r
  have h1' : ((r : ℝ) * r + 1 ≤ (n : ℝ) + r) := by exact_mod_cast (by omega : r * r + 1 ≤ n + r)
  have h2' : ((n : ℝ) ≤ (r : ℝ) * r + r) := by exact_mod_cast h2
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [round_eq, Int.floor_eq_iff]
  push_cast
  constructor
  · have : (r : ℝ) - 1 / 2 ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by linarith) (by positivity)]
      nlinarith
    linarith
  · have : Real.sqrt n < (r : ℝ) + 1 / 2 := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    linarith

/-- Every `n ≥ 1` lies in some block `r` (so `A000194(n)` is well defined). -/
theorem exists_block (n : ℕ) (hn : 1 ≤ n) : ∃ r, r * r - r + 1 ≤ n ∧ n ≤ r * r + r := by
  have hs1 := Nat.sqrt_le' n
  have hs2 := Nat.lt_succ_sqrt' n
  generalize Nat.sqrt n = s at hs1 hs2
  have hss : s ≤ s * s := Nat.le_mul_self s
  have hsq : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
  rw [pow_two] at hs1
  rw [Nat.succ_eq_add_one, pow_two, hsq] at hs2
  by_cases h : n ≤ s * s + s
  · refine ⟨s, ?_, h⟩
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0; simpa using hn
    · have : s * s - s < s * s := Nat.sub_lt (lt_of_lt_of_le h0 hss) h0
      omega
  · have e1 : (s + 1) * (s + 1) - (s + 1) = s * s + s := by rw [hsq]; omega
    refine ⟨s + 1, ?_, ?_⟩
    · rw [e1]; omega
    · rw [hsq]; omega

/-- **Envelope, real form**: `|a n| ≤ A000194(n) = round (√n)`, i.e.
`-A000194(n) ≤ a(n) ≤ A000194(n)`. -/
theorem abs_a_le_round (n : ℕ) (hn : 1 ≤ n) : |a n| ≤ round (Real.sqrt n) := by
  obtain ⟨r, h1, h2⟩ := exists_block n hn
  rw [round_sqrt_eq n r h1 h2]
  exact abs_a_le n r h1 h2

/-- The sharp two-sided form: `-(A000194(n) - 1) ≤ a(n) ≤ A000194(n)`; in particular the
lower envelope `-A000194(n)` is never attained. -/
theorem a_bounds_round (n : ℕ) (hn : 1 ≤ n) :
    -(round (Real.sqrt n) - 1) ≤ a n ∧ a n ≤ round (Real.sqrt n) := by
  obtain ⟨r, h1, h2⟩ := exists_block n hn
  rw [round_sqrt_eq n r h1 h2]
  exact a_bounds n r h1 h2

theorem a_ne_neg_round (n : ℕ) (hn : 1 ≤ n) : a n ≠ -round (Real.sqrt n) := by
  have := (a_bounds_round n hn).1
  omega

/-! ## Sharpness -/

/-- The upper envelope is attained at the end of every block: `a(m² + m) = m`. -/
theorem a_sq_add (m : ℕ) (hm : 1 ≤ m) : a (m * m + m) = m := by
  have hmm : m ≤ m * m := Nat.le_mul_self m
  have h := a_block m (2 * m - 1) hm (by omega)
  rw [show m * m - m + (2 * m - 1) + 1 = m * m + m by omega] at h
  rw [h]
  split_ifs <;> omega

theorem round_sqrt_sq_add (m : ℕ) (hm : 1 ≤ m) : round (Real.sqrt ((m * m + m : ℕ) : ℝ)) = m := by
  have hmm : m ≤ m * m := Nat.le_mul_self m
  exact round_sqrt_eq (m * m + m) m (by omega) le_rfl

/-- `a(m² + m) = A000194(m² + m)`. -/
theorem a_sq_add_eq_round (m : ℕ) (hm : 1 ≤ m) :
    a (m * m + m) = round (Real.sqrt ((m * m + m : ℕ) : ℝ)) := by
  rw [a_sq_add m hm, round_sqrt_sq_add m hm]

/-- The best lower value `-(m - 1)` is attained at `n = m² - m + 3` for `m ≥ 2`. -/
theorem a_sq_sub_add_three (m : ℕ) (hm : 2 ≤ m) : a (m * m - m + 3) = -((m : ℤ) - 1) := by
  have h := a_block m 2 (by omega) (by omega)
  rw [show m * m - m + 2 + 1 = m * m - m + 3 by omega] at h
  rw [h]
  norm_num

/-- `a(m² - m + 3) = -(A000194(m² - m + 3) - 1)` for `m ≥ 2`. -/
theorem a_sq_sub_add_three_eq_round (m : ℕ) (hm : 2 ≤ m) :
    a (m * m - m + 3) = -(round (Real.sqrt ((m * m - m + 3 : ℕ) : ℝ)) - 1) := by
  have hmm : m ≤ m * m := Nat.le_mul_self m
  have h2m : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
  rw [round_sqrt_eq (m * m - m + 3) m (by omega) (by omega), a_sq_sub_add_three m hm]

/-- The lower bound `-(r - 1)` is attained in every block `r ≥ 1`. -/
theorem lower_attained (r : ℕ) (hr : 1 ≤ r) :
    ∃ n, r * r - r + 1 ≤ n ∧ n ≤ r * r + r ∧ a n = -((r : ℤ) - 1) := by
  have hrr : r ≤ r * r := Nat.le_mul_self r
  rcases Nat.lt_or_ge r 2 with h | h
  · obtain rfl : r = 1 := by omega
    exact ⟨1, by norm_num, by norm_num, by rw [a_one]; norm_num⟩
  · have h2r : 2 * r ≤ r * r := Nat.mul_le_mul_right r h
    exact ⟨r * r - r + 3, by omega, by omega, a_sq_sub_add_three r h⟩

end OeisA337835
