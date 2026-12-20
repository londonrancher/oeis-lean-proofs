import OeisProofs.A399658.Upper

/-!
# Computational core: the site with four unused exits at `n = 7949190205`

This failure of the author's local conjecture was found by Alper Ferudun (communicated by
the author, Dec 2026).  Here: `2 n - 5 = 3 q` with `q = 5299460135`; the mirrored sites `q + 3`
and `2 q + 3` avoid level 2.  The kernel check below walks back from these two sites
through level 2 (modulus `2 n - 3`, order of `2` equal to `2100`) and level 1 (modulus
`2 n - 1`, order `180`) and shows that every level-0 candidate fails to be a power of `2`
modulo `2 n + 1` (orbit invariants modulo the prime factors `3, 31, 43, 47, 251, 337`).
-/

namespace OeisA399658
namespace Alper

/-- `n`. -/
local notation "nA" => (7949190205 : ℕ)
local notation "M0" => (15898380411 : ℕ)
local notation "M1" => (15898380409 : ℕ)
local notation "M2" => (15898380407 : ℕ)
local notation "qA" => (5299460135 : ℕ)
/-- `2⁻¹ mod M1`. -/
local notation "inv1" => (7949190205 : ℕ)
/-- `2⁻¹ mod M2`. -/
local notation "inv2" => (7949190204 : ℕ)

/-- Prime factors `P` of `M0` with an exponent `o` such that `2 ^ o ≡ 1 (mod P)`. -/
def LA : List (ℕ × ℕ) := [(3, 2), (31, 5), (43, 14), (47, 23), (251, 50), (337, 21)]
/-- Prime factors `P` of `M0` with `A` such that `2 ^ (70 A) ≡ 1 (mod P)`. -/
def LB : List (ℕ × ℕ) := [(3, 1), (31, 1), (43, 1), (47, 23), (251, 5), (337, 3)]

/-- Test A: some invariant `b ^ o mod P` differs from `1`. -/
def tA (b : ℕ) : Bool := LA.any fun p => (b % p.1) ^ p.2 % p.1 != 1
/-- Test B: for every residue `r` of the exponent modulo `70` some prime is incompatible. -/
def tB (b : ℕ) : Bool :=
  (List.range 70).all fun r => LB.any fun p => (b % p.1) ^ p.2 % p.1 != 2 ^ (p.2 * r) % p.1

/-- `b` is not a level-0 bad coordinate in range. -/
def chk0 (b : ℕ) : Bool := b < 2 || 2 * nA - 1 < b || tA b || tB b

def lev1 (c : ℕ) : Bool :=
  (List.range 180).all fun k => chk0 (1 + inv1 ^ k % M1 * (c - 1) % M1)

/-- One level-2 predecessor candidate of the coordinate `t + 2`. -/
def lev2b (t j : ℕ) : Bool :=
  let c := 2 + inv2 ^ j % M2 * t % M2
  c < 3 || 2 * nA - 2 < c || lev1 c

def lev2 (t lo hi : ℕ) : Bool := (List.range' lo (hi - lo)).all (lev2b t)

/-! The kernel checks, in chunks of 50 exponents (to bound the kernel's memory). -/

set_option maxRecDepth 100000
theorem ck1_0 : lev2 5299460136 0 50 = true := by decide +kernel
theorem ck1_1 : lev2 5299460136 50 100 = true := by decide +kernel
theorem ck1_2 : lev2 5299460136 100 150 = true := by decide +kernel
theorem ck1_3 : lev2 5299460136 150 200 = true := by decide +kernel
theorem ck1_4 : lev2 5299460136 200 250 = true := by decide +kernel
theorem ck1_5 : lev2 5299460136 250 300 = true := by decide +kernel
theorem ck1_6 : lev2 5299460136 300 350 = true := by decide +kernel
theorem ck1_7 : lev2 5299460136 350 400 = true := by decide +kernel
theorem ck1_8 : lev2 5299460136 400 450 = true := by decide +kernel
theorem ck1_9 : lev2 5299460136 450 500 = true := by decide +kernel
theorem ck1_10 : lev2 5299460136 500 550 = true := by decide +kernel
theorem ck1_11 : lev2 5299460136 550 600 = true := by decide +kernel
theorem ck1_12 : lev2 5299460136 600 650 = true := by decide +kernel
theorem ck1_13 : lev2 5299460136 650 700 = true := by decide +kernel
theorem ck1_14 : lev2 5299460136 700 750 = true := by decide +kernel
theorem ck1_15 : lev2 5299460136 750 800 = true := by decide +kernel
theorem ck1_16 : lev2 5299460136 800 850 = true := by decide +kernel
theorem ck1_17 : lev2 5299460136 850 900 = true := by decide +kernel
theorem ck1_18 : lev2 5299460136 900 950 = true := by decide +kernel
theorem ck1_19 : lev2 5299460136 950 1000 = true := by decide +kernel
theorem ck1_20 : lev2 5299460136 1000 1050 = true := by decide +kernel
theorem ck1_21 : lev2 5299460136 1050 1100 = true := by decide +kernel
theorem ck1_22 : lev2 5299460136 1100 1150 = true := by decide +kernel
theorem ck1_23 : lev2 5299460136 1150 1200 = true := by decide +kernel
theorem ck1_24 : lev2 5299460136 1200 1250 = true := by decide +kernel
theorem ck1_25 : lev2 5299460136 1250 1300 = true := by decide +kernel
theorem ck1_26 : lev2 5299460136 1300 1350 = true := by decide +kernel
theorem ck1_27 : lev2 5299460136 1350 1400 = true := by decide +kernel
theorem ck1_28 : lev2 5299460136 1400 1450 = true := by decide +kernel
theorem ck1_29 : lev2 5299460136 1450 1500 = true := by decide +kernel
theorem ck1_30 : lev2 5299460136 1500 1550 = true := by decide +kernel
theorem ck1_31 : lev2 5299460136 1550 1600 = true := by decide +kernel
theorem ck1_32 : lev2 5299460136 1600 1650 = true := by decide +kernel
theorem ck1_33 : lev2 5299460136 1650 1700 = true := by decide +kernel
theorem ck1_34 : lev2 5299460136 1700 1750 = true := by decide +kernel
theorem ck1_35 : lev2 5299460136 1750 1800 = true := by decide +kernel
theorem ck1_36 : lev2 5299460136 1800 1850 = true := by decide +kernel
theorem ck1_37 : lev2 5299460136 1850 1900 = true := by decide +kernel
theorem ck1_38 : lev2 5299460136 1900 1950 = true := by decide +kernel
theorem ck1_39 : lev2 5299460136 1950 2000 = true := by decide +kernel
theorem ck1_40 : lev2 5299460136 2000 2050 = true := by decide +kernel
theorem ck1_41 : lev2 5299460136 2050 2100 = true := by decide +kernel

theorem ck2_0 : lev2 10598920271 0 50 = true := by decide +kernel
theorem ck2_1 : lev2 10598920271 50 100 = true := by decide +kernel
theorem ck2_2 : lev2 10598920271 100 150 = true := by decide +kernel
theorem ck2_3 : lev2 10598920271 150 200 = true := by decide +kernel
theorem ck2_4 : lev2 10598920271 200 250 = true := by decide +kernel
theorem ck2_5 : lev2 10598920271 250 300 = true := by decide +kernel
theorem ck2_6 : lev2 10598920271 300 350 = true := by decide +kernel
theorem ck2_7 : lev2 10598920271 350 400 = true := by decide +kernel
theorem ck2_8 : lev2 10598920271 400 450 = true := by decide +kernel
theorem ck2_9 : lev2 10598920271 450 500 = true := by decide +kernel
theorem ck2_10 : lev2 10598920271 500 550 = true := by decide +kernel
theorem ck2_11 : lev2 10598920271 550 600 = true := by decide +kernel
theorem ck2_12 : lev2 10598920271 600 650 = true := by decide +kernel
theorem ck2_13 : lev2 10598920271 650 700 = true := by decide +kernel
theorem ck2_14 : lev2 10598920271 700 750 = true := by decide +kernel
theorem ck2_15 : lev2 10598920271 750 800 = true := by decide +kernel
theorem ck2_16 : lev2 10598920271 800 850 = true := by decide +kernel
theorem ck2_17 : lev2 10598920271 850 900 = true := by decide +kernel
theorem ck2_18 : lev2 10598920271 900 950 = true := by decide +kernel
theorem ck2_19 : lev2 10598920271 950 1000 = true := by decide +kernel
theorem ck2_20 : lev2 10598920271 1000 1050 = true := by decide +kernel
theorem ck2_21 : lev2 10598920271 1050 1100 = true := by decide +kernel
theorem ck2_22 : lev2 10598920271 1100 1150 = true := by decide +kernel
theorem ck2_23 : lev2 10598920271 1150 1200 = true := by decide +kernel
theorem ck2_24 : lev2 10598920271 1200 1250 = true := by decide +kernel
theorem ck2_25 : lev2 10598920271 1250 1300 = true := by decide +kernel
theorem ck2_26 : lev2 10598920271 1300 1350 = true := by decide +kernel
theorem ck2_27 : lev2 10598920271 1350 1400 = true := by decide +kernel
theorem ck2_28 : lev2 10598920271 1400 1450 = true := by decide +kernel
theorem ck2_29 : lev2 10598920271 1450 1500 = true := by decide +kernel
theorem ck2_30 : lev2 10598920271 1500 1550 = true := by decide +kernel
theorem ck2_31 : lev2 10598920271 1550 1600 = true := by decide +kernel
theorem ck2_32 : lev2 10598920271 1600 1650 = true := by decide +kernel
theorem ck2_33 : lev2 10598920271 1650 1700 = true := by decide +kernel
theorem ck2_34 : lev2 10598920271 1700 1750 = true := by decide +kernel
theorem ck2_35 : lev2 10598920271 1750 1800 = true := by decide +kernel
theorem ck2_36 : lev2 10598920271 1800 1850 = true := by decide +kernel
theorem ck2_37 : lev2 10598920271 1850 1900 = true := by decide +kernel
theorem ck2_38 : lev2 10598920271 1900 1950 = true := by decide +kernel
theorem ck2_39 : lev2 10598920271 1950 2000 = true := by decide +kernel
theorem ck2_40 : lev2 10598920271 2000 2050 = true := by decide +kernel
theorem ck2_41 : lev2 10598920271 2050 2100 = true := by decide +kernel

/-- Small arithmetic facts used by the proof, checked by the kernel. -/
theorem LA_ok : LA.all (fun p => M0 % p.1 == 0 && 1 < p.1 && 2 ^ p.2 % p.1 == 1) = true := by
  decide +kernel
theorem LB_ok : LB.all (fun p => M0 % p.1 == 0 && 1 < p.1 && 2 ^ (p.2 * 70) % p.1 == 1) = true := by
  decide +kernel
theorem inv1_ok : 2 * inv1 % M1 = 1 := by decide +kernel
theorem inv2_ok : 2 * inv2 % M2 = 1 := by decide +kernel
theorem per1 : inv1 ^ 180 % M1 = 1 := by decide +kernel
theorem per2 : inv2 ^ 2100 % M2 = 1 := by decide +kernel
theorem per0 : 2 ^ 24150 % M0 = 1 := by decide +kernel

end Alper
end OeisA399658
