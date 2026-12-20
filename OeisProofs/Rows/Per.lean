import OeisProofs.Rows.Defs
import OeisProofs.Rows.FastP

/-!
# Rows that become periodic (no gliders): exact pre-period and period

For every `n ≤ 88` except `56, 71, 72, 75, 78, 82, 85, 86, 87, 88` the row of `n` cells becomes
exactly periodic. `T n` and `p n` are the exact pre-period and period (from simulation; every
value is checked by the kernel in `chk n`).
-/

namespace Life.Rows

open Life Rows.FastP

def T : ℕ → ℕ
  | 1 => 1
  | 2 => 1
  | 4 => 2
  | 5 => 6
  | 6 => 12
  | 7 => 14
  | 8 => 48
  | 9 => 20
  | 10 => 2
  | 11 => 15
  | 12 => 15
  | 13 => 24
  | 14 => 28
  | 15 => 40
  | 16 => 32
  | 17 => 24
  | 18 => 20
  | 19 => 25
  | 20 => 20
  | 21 => 19
  | 22 => 35
  | 23 => 30
  | 24 => 28
  | 25 => 93
  | 26 => 24
  | 27 => 28
  | 28 => 33
  | 29 => 36
  | 30 => 103
  | 31 => 148
  | 32 => 60
  | 33 => 580
  | 34 => 42
  | 35 => 57
  | 36 => 91
  | 37 => 106
  | 38 => 262
  | 39 => 276
  | 40 => 49
  | 41 => 209
  | 42 => 57
  | 43 => 52
  | 44 => 56
  | 45 => 97
  | 46 => 54
  | 47 => 168
  | 48 => 194
  | 49 => 811
  | 50 => 103
  | 51 => 52
  | 52 => 52
  | 53 => 83
  | 54 => 57
  | 55 => 79
  | 57 => 416
  | 58 => 62
  | 59 => 62
  | 60 => 312
  | 61 => 115
  | 62 => 116
  | 63 => 168
  | 64 => 235
  | 65 => 102
  | 66 => 123
  | 67 => 261
  | 68 => 452
  | 69 => 508
  | 70 => 102
  | 73 => 179
  | 74 => 319
  | 76 => 421
  | 77 => 646
  | 79 => 219
  | 80 => 519
  | 81 => 373
  | 83 => 626
  | 84 => 652
  | _ => 0

def p : ℕ → ℕ
  | 3 => 2
  | 5 => 2
  | 9 => 2
  | 10 => 15
  | 11 => 2
  | 13 => 2
  | 16 => 2
  | 21 => 2
  | 25 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 33 => 2
  | 37 => 2
  | 41 => 3
  | 42 => 2
  | 45 => 2
  | 47 => 2
  | 48 => 2
  | 50 => 2
  | 51 => 2
  | 53 => 2
  | 54 => 2
  | 55 => 2
  | 57 => 2
  | 60 => 2
  | 61 => 2
  | 62 => 2
  | 63 => 2
  | 65 => 2
  | 66 => 2
  | 67 => 2
  | 68 => 2
  | 69 => 2
  | 70 => 2
  | 73 => 2
  | 74 => 2
  | 76 => 2
  | 77 => 2
  | 79 => 2
  | 80 => 2
  | 81 => 2
  | 84 => 2
  | _ => 1

def CHKP (n : ℕ) : Bool :=
  inside (rowL n) && valid (enc (rowL n)) && stabChk (T n) (p n) (enc (rowL n))

theorem p_pos (n : ℕ) : 0 < p n := by unfold p; split <;> norm_num

theorem perFacts {n : ℕ} (h : CHKP n = true) :
    run (row n) (T n + p n) = run (row n) (T n) ∧
      (∀ q, 0 < q → q < p n → run (row n) (T n + q) ≠ run (row n) (T n)) ∧
      (T n = 0 ∨ run (row n) (T n - 1 + p n) ≠ run (row n) (T n - 1)) := by
  simp only [CHKP, Bool.and_eq_true] at h
  exact stabChk_spec (rep_enc h.1.1 h.1.2) h.2

/-- Exact fate: periodic from `T n` with period `p n`; `T n` and `p n` are least. -/
theorem perFate {n : ℕ} (h : CHKP n = true) :
    Stab (row n) (T n) (p n) ∧ (∀ T' q, Stab (row n) T' q → T n ≤ T') ∧
      (∀ T' q, Stab (row n) T' q → p n ≤ q) := by
  obtain ⟨e, hq, hpre⟩ := perFacts h
  exact ⟨stab_of_eq (p_pos n) e, stab_least_time (p_pos n) e hpre, stab_least_period e hq⟩

theorem perStatPer {n : ℕ} (h : CHKP n = true) : StatPer (row n) (p n) := by
  obtain ⟨e, hq, -⟩ := perFacts h
  exact statPer_of_stab (p_pos n) e hq

theorem perNcard {n : ℕ} (h : CHKP n = true) : (Set.range (run (row n))).ncard = T n + p n := by
  obtain ⟨e, hq, hpre⟩ := perFacts h
  exact range_ncard (p_pos n) e hq hpre

theorem chk0 : CHKP 0 = true := by decide +kernel
theorem chk1 : CHKP 1 = true := by decide +kernel
theorem chk2 : CHKP 2 = true := by decide +kernel
theorem chk3 : CHKP 3 = true := by decide +kernel
theorem chk4 : CHKP 4 = true := by decide +kernel
theorem chk5 : CHKP 5 = true := by decide +kernel
theorem chk6 : CHKP 6 = true := by decide +kernel
theorem chk7 : CHKP 7 = true := by decide +kernel
theorem chk8 : CHKP 8 = true := by decide +kernel
theorem chk9 : CHKP 9 = true := by decide +kernel
theorem chk10 : CHKP 10 = true := by decide +kernel
theorem chk11 : CHKP 11 = true := by decide +kernel
theorem chk12 : CHKP 12 = true := by decide +kernel
theorem chk13 : CHKP 13 = true := by decide +kernel
theorem chk14 : CHKP 14 = true := by decide +kernel
theorem chk15 : CHKP 15 = true := by decide +kernel
theorem chk16 : CHKP 16 = true := by decide +kernel
theorem chk17 : CHKP 17 = true := by decide +kernel
theorem chk18 : CHKP 18 = true := by decide +kernel
theorem chk19 : CHKP 19 = true := by decide +kernel
theorem chk20 : CHKP 20 = true := by decide +kernel
theorem chk21 : CHKP 21 = true := by decide +kernel
theorem chk22 : CHKP 22 = true := by decide +kernel
theorem chk23 : CHKP 23 = true := by decide +kernel
theorem chk24 : CHKP 24 = true := by decide +kernel
theorem chk25 : CHKP 25 = true := by decide +kernel
theorem chk26 : CHKP 26 = true := by decide +kernel
theorem chk27 : CHKP 27 = true := by decide +kernel
theorem chk28 : CHKP 28 = true := by decide +kernel
theorem chk29 : CHKP 29 = true := by decide +kernel
theorem chk30 : CHKP 30 = true := by decide +kernel
theorem chk31 : CHKP 31 = true := by decide +kernel
theorem chk32 : CHKP 32 = true := by decide +kernel
theorem chk33 : CHKP 33 = true := by decide +kernel
theorem chk34 : CHKP 34 = true := by decide +kernel
theorem chk35 : CHKP 35 = true := by decide +kernel
theorem chk36 : CHKP 36 = true := by decide +kernel
theorem chk37 : CHKP 37 = true := by decide +kernel
theorem chk38 : CHKP 38 = true := by decide +kernel
theorem chk39 : CHKP 39 = true := by decide +kernel
theorem chk40 : CHKP 40 = true := by decide +kernel
theorem chk41 : CHKP 41 = true := by decide +kernel
theorem chk42 : CHKP 42 = true := by decide +kernel
theorem chk43 : CHKP 43 = true := by decide +kernel
theorem chk44 : CHKP 44 = true := by decide +kernel
theorem chk45 : CHKP 45 = true := by decide +kernel
theorem chk46 : CHKP 46 = true := by decide +kernel
theorem chk47 : CHKP 47 = true := by decide +kernel
theorem chk48 : CHKP 48 = true := by decide +kernel
theorem chk49 : CHKP 49 = true := by decide +kernel
theorem chk50 : CHKP 50 = true := by decide +kernel
theorem chk51 : CHKP 51 = true := by decide +kernel
theorem chk52 : CHKP 52 = true := by decide +kernel
theorem chk53 : CHKP 53 = true := by decide +kernel
theorem chk54 : CHKP 54 = true := by decide +kernel
theorem chk55 : CHKP 55 = true := by decide +kernel
theorem chk57 : CHKP 57 = true := by decide +kernel
theorem chk58 : CHKP 58 = true := by decide +kernel
theorem chk59 : CHKP 59 = true := by decide +kernel
theorem chk60 : CHKP 60 = true := by decide +kernel
theorem chk61 : CHKP 61 = true := by decide +kernel
theorem chk62 : CHKP 62 = true := by decide +kernel
theorem chk63 : CHKP 63 = true := by decide +kernel
theorem chk64 : CHKP 64 = true := by decide +kernel
theorem chk65 : CHKP 65 = true := by decide +kernel
theorem chk66 : CHKP 66 = true := by decide +kernel
theorem chk67 : CHKP 67 = true := by decide +kernel
theorem chk68 : CHKP 68 = true := by decide +kernel
theorem chk69 : CHKP 69 = true := by decide +kernel
theorem chk70 : CHKP 70 = true := by decide +kernel
theorem chk73 : CHKP 73 = true := by decide +kernel
theorem chk74 : CHKP 74 = true := by decide +kernel
theorem chk76 : CHKP 76 = true := by decide +kernel
theorem chk77 : CHKP 77 = true := by decide +kernel
theorem chk79 : CHKP 79 = true := by decide +kernel
theorem chk80 : CHKP 80 = true := by decide +kernel
theorem chk81 : CHKP 81 = true := by decide +kernel
theorem chk83 : CHKP 83 = true := by decide +kernel
theorem chk84 : CHKP 84 = true := by decide +kernel

end Life.Rows
