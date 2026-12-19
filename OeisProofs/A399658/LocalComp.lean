import OeisProofs.A399658.Upper

/-!
# Computational core for the site with four unused exits at `n = 2 ^ 63`

Everything here is a finite computation checked by the Lean kernel (`decide +kernel`),
plus the correctness of the modular power function used in it.
-/

namespace OeisA399658
namespace Local

/-- Modular power by repeated squaring, with fuel. -/
def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, k, m =>
    if k = 0 then 1 % m else
      if k % 2 = 1 then a * pm f (a * a % m) (k / 2) m % m else pm f (a * a % m) (k / 2) m

theorem pm_eq (f : ℕ) : ∀ a k m : ℕ, k < 2 ^ f → pm f a k m = a ^ k % m := by
  induction f with
  | zero =>
    intro a k m hk
    have h0 : k = 0 := by simpa using hk
    subst h0
    simp [pm]
  | succ f ih =>
    intro a k m hk
    have hk' : k / 2 < 2 ^ f := by
      apply Nat.div_lt_of_lt_mul
      rw [pow_succ, Nat.mul_comm] at hk
      exact hk
    have e : a ^ k = (a * a) ^ (k / 2) * a ^ (k % 2) := by
      rw [← sq, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [pm]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ _ _ hk', ← Nat.pow_mod, Nat.mul_mod_mod, e, h1, pow_one, Nat.mul_comm]
    · have h2 : k % 2 = 0 := by omega
      rw [ih _ _ _ hk', ← Nat.pow_mod, e, h2, pow_zero, Nat.mul_one]

theorem pm_eq64 (a k m : ℕ) (hk : k < 18446744073709551616) : pm 64 a k m = a ^ k % m :=
  pm_eq 64 a k m (by norm_num; exact hk)

/-- `2 ^ 64 + 1`. -/
local notation "Np" => (18446744073709551617 : ℕ)
/-- `2 ^ 64 - 1`. -/
local notation "Nm" => (18446744073709551615 : ℕ)
/-- `2 ^ 64 - 3 = 13 * 3889 * 364870227143809`. -/
local notation "MM" => (18446744073709551613 : ℕ)
/-- `(2 ^ 64 - 5) / 11`. -/
local notation "Q" => (1676976733973595601 : ℕ)
local notation "P1" => (13 : ℕ)
local notation "P2" => (3889 : ℕ)
local notation "P3" => (364870227143809 : ℕ)
local notation "o1" => (12 : ℕ)
local notation "o2" => (648 : ℕ)
local notation "o3" => (60811704523968 : ℕ)
local notation "A1" => (1 : ℕ)
local notation "A2" => (27 : ℕ)
local notation "A3" => (2533821021832 : ℕ)

/-- The candidates for level-one bad sites. -/
def c1 (i j : ℕ) : ℕ := (2 ^ j * (2 ^ i % Np - 1)) % Nm + 1

/-- Orbit invariants `x ↦ x ^ o mod P` separate `s` from `T`. -/
def testA (s T : ℕ) : Bool :=
  pm 64 s o1 P1 != pm 64 T o1 P1 || pm 64 s o2 P2 != pm 64 T o2 P2 ||
    pm 64 s o3 P3 != pm 64 T o3 P3

/-- No residue `r` of the exponent modulo `24` is compatible with all three prime factors. -/
def testB (s T : ℕ) : Bool :=
  (List.range 24).all fun r =>
    !(pm 64 T A1 P1 == pm 64 2 (A1 * r) P1 * pm 64 s A1 P1 % P1 &&
      pm 64 T A2 P2 == pm 64 2 (A2 * r) P2 * pm 64 s A2 P2 % P2 &&
      pm 64 T A3 P3 == pm 64 2 (A3 * r) P3 * pm 64 s A3 P3 % P3)

def chk (c T : ℕ) : Bool := c < 3 || Nm - 1 < c || testA (c - 2) T || testB (c - 2) T

def allChk : Bool :=
  (List.range 128).all fun i => (List.range 64).all fun j => (List.range 10).all fun v =>
    chk (c1 i j) ((v + 1) * Q + 1)

set_option maxRecDepth 100000 in
theorem allChk_true : allChk = true := by decide +kernel

theorem dvd1 : P1 ∣ MM := by decide +kernel
theorem dvd2 : P2 ∣ MM := by decide +kernel
theorem dvd3 : P3 ∣ MM := by decide +kernel
theorem ord1 : pm 64 2 o1 P1 = 1 := by decide +kernel
theorem ord2 : pm 64 2 o2 P2 = 1 := by decide +kernel
theorem ord3 : pm 64 2 o3 P3 = 1 := by decide +kernel
theorem ordB1 : pm 64 2 (A1 * 24) P1 = 1 := by decide +kernel
theorem ordB2 : pm 64 2 (A2 * 24) P2 = 1 := by decide +kernel
theorem ordB3 : pm 64 2 (A3 * 24) P3 = 1 := by decide +kernel
theorem per0 : 2 ^ 128 ≡ 1 [MOD Np] := by decide +kernel
theorem per1 : 2 ^ 64 ≡ 1 [MOD Nm] := by decide +kernel
theorem copQ : Nat.Coprime Q 2 := by decide +kernel

end Local
end OeisA399658
