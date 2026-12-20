import OeisProofs.Squares.Defs
import OeisProofs.Squares.FastC

/-!
# Checkerboard squares (A352285): exact pre-period and period for the patterns that become periodic

`TC n`, `pC n` (simulation data, checked by the kernel in `chkC_n`).
-/

namespace Life.Sq

open Life Squares.FastC

def TC : ℕ → ℕ
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 3
  | 6 => 4
  | 7 => 4
  | 8 => 4
  | 9 => 40
  | 10 => 7
  | 11 => 58
  | 12 => 9
  | 13 => 38
  | 14 => 8
  | 15 => 37
  | 16 => 29
  | 17 => 71
  | 18 => 55
  | 19 => 51
  | 20 => 41
  | 21 => 49
  | 22 => 70
  | 23 => 60
  | 24 => 93
  | 25 => 102
  | 26 => 79
  | 27 => 333
  | 28 => 123
  | 29 => 181
  | 30 => 69
  | 31 => 200
  | 32 => 279
  | 33 => 372
  | 34 => 117
  | 35 => 188
  | 36 => 212
  | 37 => 122
  | 38 => 137
  | 39 => 263
  | 40 => 576
  | 41 => 96
  | 42 => 149
  | 43 => 225
  | 44 => 169
  | 45 => 150
  | 46 => 276
  | 48 => 304
  | 49 => 281
  | 50 => 106
  | 51 => 215
  | 52 => 160
  | 53 => 206
  | 54 => 197
  | 56 => 359
  | 57 => 221
  | 58 => 355
  | 60 => 447
  | 61 => 178
  | 62 => 314
  | 63 => 431
  | _ => 0

def pC : ℕ → ℕ
  | 5 => 2
  | 9 => 2
  | 11 => 2
  | 13 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 23 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 29 => 2
  | 31 => 2
  | 33 => 2
  | 36 => 2
  | 37 => 2
  | 38 => 2
  | 40 => 2
  | 41 => 2
  | 42 => 2
  | 43 => 2
  | 45 => 2
  | 46 => 2
  | 48 => 2
  | 49 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 2
  | 56 => 2
  | 57 => 2
  | 58 => 2
  | 60 => 2
  | 61 => 2
  | 62 => 2
  | 63 => 2
  | _ => 1

def CHKC (n : ℕ) : Bool :=
  inside (cbL n) && valid (enc (cbL n)) && stabChk (TC n) (pC n) (enc (cbL n))

theorem pC_pos (n : ℕ) : 0 < pC n := by unfold pC; split <;> norm_num

theorem fateC {n : ℕ} (h : CHKC n = true) :
    Stab (cb n) (TC n) (pC n) ∧ (∀ T' q, Stab (cb n) T' q → TC n ≤ T') ∧
      (∀ T' q, Stab (cb n) T' q → pC n ≤ q) := by
  simp only [CHKC, Bool.and_eq_true] at h
  obtain ⟨e, hq, hpre⟩ := stabChk_spec (rep_enc h.1.1 h.1.2) h.2
  exact ⟨stab_of_eq (pC_pos n) e, stab_least_time (pC_pos n) e hpre, stab_least_period e hq⟩

theorem chkC1 : CHKC 1 = true := by decide +kernel
theorem chkC2 : CHKC 2 = true := by decide +kernel
theorem chkC3 : CHKC 3 = true := by decide +kernel
theorem chkC4 : CHKC 4 = true := by decide +kernel
theorem chkC5 : CHKC 5 = true := by decide +kernel
theorem chkC6 : CHKC 6 = true := by decide +kernel
theorem chkC7 : CHKC 7 = true := by decide +kernel
theorem chkC8 : CHKC 8 = true := by decide +kernel
theorem chkC9 : CHKC 9 = true := by decide +kernel
theorem chkC10 : CHKC 10 = true := by decide +kernel
theorem chkC11 : CHKC 11 = true := by decide +kernel
theorem chkC12 : CHKC 12 = true := by decide +kernel
theorem chkC13 : CHKC 13 = true := by decide +kernel
theorem chkC14 : CHKC 14 = true := by decide +kernel
theorem chkC15 : CHKC 15 = true := by decide +kernel
theorem chkC16 : CHKC 16 = true := by decide +kernel
theorem chkC17 : CHKC 17 = true := by decide +kernel
theorem chkC18 : CHKC 18 = true := by decide +kernel
theorem chkC19 : CHKC 19 = true := by decide +kernel
theorem chkC20 : CHKC 20 = true := by decide +kernel
theorem chkC21 : CHKC 21 = true := by decide +kernel
theorem chkC22 : CHKC 22 = true := by decide +kernel
theorem chkC23 : CHKC 23 = true := by decide +kernel
theorem chkC24 : CHKC 24 = true := by decide +kernel
theorem chkC25 : CHKC 25 = true := by decide +kernel
theorem chkC26 : CHKC 26 = true := by decide +kernel
theorem chkC27 : CHKC 27 = true := by decide +kernel
theorem chkC28 : CHKC 28 = true := by decide +kernel
theorem chkC29 : CHKC 29 = true := by decide +kernel
theorem chkC30 : CHKC 30 = true := by decide +kernel
theorem chkC31 : CHKC 31 = true := by decide +kernel
theorem chkC32 : CHKC 32 = true := by decide +kernel
theorem chkC33 : CHKC 33 = true := by decide +kernel
theorem chkC34 : CHKC 34 = true := by decide +kernel
theorem chkC35 : CHKC 35 = true := by decide +kernel
theorem chkC36 : CHKC 36 = true := by decide +kernel
theorem chkC37 : CHKC 37 = true := by decide +kernel
theorem chkC38 : CHKC 38 = true := by decide +kernel
theorem chkC39 : CHKC 39 = true := by decide +kernel
theorem chkC40 : CHKC 40 = true := by decide +kernel
theorem chkC41 : CHKC 41 = true := by decide +kernel
theorem chkC42 : CHKC 42 = true := by decide +kernel
theorem chkC43 : CHKC 43 = true := by decide +kernel
theorem chkC44 : CHKC 44 = true := by decide +kernel
theorem chkC45 : CHKC 45 = true := by decide +kernel
theorem chkC46 : CHKC 46 = true := by decide +kernel
theorem chkC48 : CHKC 48 = true := by decide +kernel
theorem chkC49 : CHKC 49 = true := by decide +kernel
theorem chkC50 : CHKC 50 = true := by decide +kernel
theorem chkC51 : CHKC 51 = true := by decide +kernel
theorem chkC52 : CHKC 52 = true := by decide +kernel
theorem chkC53 : CHKC 53 = true := by decide +kernel
theorem chkC54 : CHKC 54 = true := by decide +kernel
theorem chkC56 : CHKC 56 = true := by decide +kernel
theorem chkC57 : CHKC 57 = true := by decide +kernel
theorem chkC58 : CHKC 58 = true := by decide +kernel
theorem chkC60 : CHKC 60 = true := by decide +kernel
theorem chkC61 : CHKC 61 = true := by decide +kernel
theorem chkC62 : CHKC 62 = true := by decide +kernel
theorem chkC63 : CHKC 63 = true := by decide +kernel

end Life.Sq
