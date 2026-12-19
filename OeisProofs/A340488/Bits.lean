import Mathlib.Tactic

/-!
# OEIS A340488: XOR toolkit

`hb b n` is the bit `2 ^ n` if `b` and `0` otherwise; numbers below `2 ^ (n + 1)` are written as
`hb b n ^^^ x` with `x < 2 ^ n`.
-/

namespace OeisA340488

theorem xor_left_comm' (a b c : ℕ) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

theorem xor_cancel_left' (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor_right_inj' {a b c : ℕ} (h : a ^^^ b = a ^^^ c) : b = c := by
  rw [← xor_cancel_left' a b, h, xor_cancel_left']

theorem two_pow_add_eq_xor {n d : ℕ} (h : d < 2 ^ n) : 2 ^ n + d = 2 ^ n ^^^ d := by
  have h1 : 2 ^ n + d = 2 ^ n * 1 + d := by ring
  rw [h1, Nat.two_pow_add_eq_or_of_lt h, Nat.mul_one]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : n = i
  · subst hi
    rw [Nat.testBit_lt_two_pow h]
    simp
  · simp [hi]

theorem add_two_pow_eq_xor {n d : ℕ} (h : d < 2 ^ n) : d + 2 ^ n = 2 ^ n ^^^ d := by
  rw [Nat.add_comm, two_pow_add_eq_xor h]

/-- The bit `2 ^ n` or `0`. -/
def hb (b : Bool) (n : ℕ) : ℕ := if b then 2 ^ n else 0

@[simp] theorem hb_false (n : ℕ) : hb false n = 0 := rfl

@[simp] theorem hb_true (n : ℕ) : hb true n = 2 ^ n := rfl

theorem hb_xor_eq_add (b : Bool) {n x : ℕ} (hx : x < 2 ^ n) :
    hb b n ^^^ x = (if b then 2 ^ n else 0) + x := by
  cases b
  · simp
  · simp [two_pow_add_eq_xor hx]

theorem hb_xor_two_pow (b : Bool) (n : ℕ) : hb b n ^^^ 2 ^ n = hb (!b) n := by
  cases b <;> simp [Nat.xor_self]

theorem hb_lt (b : Bool) (n : ℕ) : hb b n < 2 ^ (n + 1) := by
  cases b
  · simp
  · simp [pow_succ]

theorem hb_xor_lt (b : Bool) {n x : ℕ} (hx : x < 2 ^ n) : hb b n ^^^ x < 2 ^ (n + 1) := by
  rw [hb_xor_eq_add b hx]
  have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  split_ifs <;> omega

theorem hb_xor_inj {b c : Bool} {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : hb b n ^^^ x = hb c n ^^^ y) : b = c ∧ x = y := by
  rw [hb_xor_eq_add b hx, hb_xor_eq_add c hy] at h
  cases b <;> cases c <;> simp at h <;> first | exact ⟨rfl, h⟩ | omega

theorem hb_xor_hb_xor (b c : Bool) (n x : ℕ) :
    hb b n ^^^ (hb c n ^^^ x) = hb (b ^^ c) n ^^^ x := by
  cases b <;> cases c <;> simp [xor_cancel_left']

/-- Every `x < 2 ^ (n + 1)` has the form `hb h n ^^^ y` with `y < 2 ^ n`. -/
theorem exists_hb_xor {n x : ℕ} (hx : x < 2 ^ (n + 1)) :
    ∃ h y, y < 2 ^ n ∧ x = hb h n ^^^ y := by
  by_cases hlt : x < 2 ^ n
  · exact ⟨false, x, hlt, by simp⟩
  · refine ⟨true, x - 2 ^ n, ?_, ?_⟩
    · have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
    · have h1 : x - 2 ^ n < 2 ^ n := by
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        omega
      rw [hb_xor_eq_add true h1]
      simp only [ite_true]
      omega

/-- Normalise an equation between xor-expressions (associativity, commutativity, cancellation). -/
macro "xor_ac" : tactic => `(tactic| simp only [Nat.xor_assoc, Nat.xor_comm, xor_left_comm',
  Nat.xor_self, Nat.xor_zero, Nat.zero_xor, xor_cancel_left'])

theorem two_pow_succ' (n : ℕ) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring

end OeisA340488
