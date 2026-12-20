import OeisProofs.Squares.Defs
import OeisProofs.Squares.FastS

/-!
# Solid squares (A089520): exact pre-period and period for the patterns that become periodic

`TS n`, `pS n` (simulation data, checked by the kernel in `chkS_n`).
-/

namespace Life.Sq

open Life Squares.FastS

def TS : ℕ → ℕ
  | 1 => 1
  | 3 => 5
  | 4 => 4
  | 5 => 11
  | 6 => 5
  | 7 => 5
  | 8 => 6
  | 9 => 16
  | 10 => 17
  | 11 => 32
  | 12 => 9
  | 13 => 18
  | 14 => 9
  | 15 => 22
  | 16 => 11
  | 17 => 33
  | 18 => 17
  | 19 => 20
  | 20 => 12
  | 21 => 26
  | 22 => 13
  | 23 => 48
  | 24 => 15
  | 25 => 46
  | 26 => 26
  | 27 => 295
  | 28 => 45
  | 29 => 154
  | 30 => 38
  | 31 => 62
  | 32 => 309
  | 33 => 38
  | 34 => 87
  | 35 => 78
  | 36 => 53
  | 37 => 96
  | 38 => 150
  | 39 => 641
  | 40 => 69
  | 41 => 82
  | 42 => 265
  | 43 => 216
  | 44 => 70
  | 45 => 70
  | 46 => 70
  | 47 => 120
  | 48 => 401
  | 49 => 107
  | 50 => 78
  | 51 => 70
  | 52 => 351
  | 53 => 318
  | 54 => 109
  | 55 => 297
  | 56 => 95
  | 57 => 122
  | 60 => 85
  | 61 => 232
  | 62 => 294
  | 63 => 127
  | _ => 0

def pS : ℕ → ℕ
  | 3 => 2
  | 7 => 2
  | 9 => 2
  | 11 => 2
  | 17 => 2
  | 19 => 2
  | 21 => 2
  | 23 => 2
  | 25 => 2
  | 27 => 2
  | 29 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 35 => 2
  | 37 => 2
  | 38 => 2
  | 39 => 2
  | 41 => 2
  | 42 => 2
  | 43 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 2
  | 55 => 2
  | 56 => 2
  | 57 => 2
  | 60 => 2
  | 61 => 2
  | 62 => 2
  | 63 => 2
  | _ => 1

def CHKS (n : ℕ) : Bool :=
  inside (sqL n) && valid (enc (sqL n)) && stabChk (TS n) (pS n) (enc (sqL n))

theorem pS_pos (n : ℕ) : 0 < pS n := by unfold pS; split <;> norm_num

theorem fateS {n : ℕ} (h : CHKS n = true) :
    Stab (sq n) (TS n) (pS n) ∧ (∀ T' q, Stab (sq n) T' q → TS n ≤ T') ∧
      (∀ T' q, Stab (sq n) T' q → pS n ≤ q) := by
  simp only [CHKS, Bool.and_eq_true] at h
  obtain ⟨e, hq, hpre⟩ := stabChk_spec (rep_enc h.1.1 h.1.2) h.2
  exact ⟨stab_of_eq (pS_pos n) e, stab_least_time (pS_pos n) e hpre, stab_least_period e hq⟩

theorem chkS1 : CHKS 1 = true := by decide +kernel
theorem chkS2 : CHKS 2 = true := by decide +kernel
theorem chkS3 : CHKS 3 = true := by decide +kernel
theorem chkS4 : CHKS 4 = true := by decide +kernel
theorem chkS5 : CHKS 5 = true := by decide +kernel
theorem chkS6 : CHKS 6 = true := by decide +kernel
theorem chkS7 : CHKS 7 = true := by decide +kernel
theorem chkS8 : CHKS 8 = true := by decide +kernel
theorem chkS9 : CHKS 9 = true := by decide +kernel
theorem chkS10 : CHKS 10 = true := by decide +kernel
theorem chkS11 : CHKS 11 = true := by decide +kernel
theorem chkS12 : CHKS 12 = true := by decide +kernel
theorem chkS13 : CHKS 13 = true := by decide +kernel
theorem chkS14 : CHKS 14 = true := by decide +kernel
theorem chkS15 : CHKS 15 = true := by decide +kernel
theorem chkS16 : CHKS 16 = true := by decide +kernel
theorem chkS17 : CHKS 17 = true := by decide +kernel
theorem chkS18 : CHKS 18 = true := by decide +kernel
theorem chkS19 : CHKS 19 = true := by decide +kernel
theorem chkS20 : CHKS 20 = true := by decide +kernel
theorem chkS21 : CHKS 21 = true := by decide +kernel
theorem chkS22 : CHKS 22 = true := by decide +kernel
theorem chkS23 : CHKS 23 = true := by decide +kernel
theorem chkS24 : CHKS 24 = true := by decide +kernel
theorem chkS25 : CHKS 25 = true := by decide +kernel
theorem chkS26 : CHKS 26 = true := by decide +kernel
theorem chkS27 : CHKS 27 = true := by decide +kernel
theorem chkS28 : CHKS 28 = true := by decide +kernel
theorem chkS29 : CHKS 29 = true := by decide +kernel
theorem chkS30 : CHKS 30 = true := by decide +kernel
theorem chkS31 : CHKS 31 = true := by decide +kernel
theorem chkS32 : CHKS 32 = true := by decide +kernel
theorem chkS33 : CHKS 33 = true := by decide +kernel
theorem chkS34 : CHKS 34 = true := by decide +kernel
theorem chkS35 : CHKS 35 = true := by decide +kernel
theorem chkS36 : CHKS 36 = true := by decide +kernel
theorem chkS37 : CHKS 37 = true := by decide +kernel
theorem chkS38 : CHKS 38 = true := by decide +kernel
theorem chkS39 : CHKS 39 = true := by decide +kernel
theorem chkS40 : CHKS 40 = true := by decide +kernel
theorem chkS41 : CHKS 41 = true := by decide +kernel
theorem chkS42 : CHKS 42 = true := by decide +kernel
theorem chkS43 : CHKS 43 = true := by decide +kernel
theorem chkS44 : CHKS 44 = true := by decide +kernel
theorem chkS45 : CHKS 45 = true := by decide +kernel
theorem chkS46 : CHKS 46 = true := by decide +kernel
theorem chkS47 : CHKS 47 = true := by decide +kernel
theorem chkS48 : CHKS 48 = true := by decide +kernel
theorem chkS49 : CHKS 49 = true := by decide +kernel
theorem chkS50 : CHKS 50 = true := by decide +kernel
theorem chkS51 : CHKS 51 = true := by decide +kernel
theorem chkS52 : CHKS 52 = true := by decide +kernel
theorem chkS53 : CHKS 53 = true := by decide +kernel
theorem chkS54 : CHKS 54 = true := by decide +kernel
theorem chkS55 : CHKS 55 = true := by decide +kernel
theorem chkS56 : CHKS 56 = true := by decide +kernel
theorem chkS57 : CHKS 57 = true := by decide +kernel
theorem chkS60 : CHKS 60 = true := by decide +kernel
theorem chkS61 : CHKS 61 = true := by decide +kernel
theorem chkS62 : CHKS 62 = true := by decide +kernel
theorem chkS63 : CHKS 63 = true := by decide +kernel

end Life.Sq
