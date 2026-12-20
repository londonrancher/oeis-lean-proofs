import OeisProofs.Torus8.P12
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Nat.Even

/-!
# A179412 on the 8 × 8 torus

OEIS A179412: number of alive cells in the 132-pattern cycle on the 8 × 8 torus. Comments: period 66; lexicographically earliest rotation; all integers in [8,30] occur except 11, 17 and 29; mean 17.7273.

The initial pattern (EXAMPLE of A179412) has live cells (row, col)
`(2,1), (2,2), (3,1), (3,3), (4,2), (4,3), (5,2), (5,3)` on the 8 × 8 torus (`OeisProofs/Torus8/P12.lean`).
Its evolution has exact period 132 (`periodP12`, `leastP12`), and generations 66–131 are
generations 0–65 reflected by `c ↦ 7 - c` (`mirrorP12`), as the EXAMPLE says.
-/

namespace OeisA179412

open Torus8

/-- A179412: the number of live cells at generation `n`. -/
def a (n : ℕ) : ℕ := Finset.card (trun P12 n)

/-- The DATA of the OEIS entry, `a(0..71)`. -/
def DATA : List ℕ := [8, 8, 9, 10, 12, 16, 13, 23, 16, 22, 18, 24, 16, 20, 21, 23, 28, 19, 18, 18, 23, 22, 18, 27, 16, 20, 10, 10, 10, 13, 15, 19, 22, 18, 25, 18, 19, 23, 23, 20, 21, 22, 30, 19, 22, 21, 20, 28, 19, 16, 14, 9, 13, 12, 13, 14, 16, 23, 15, 19, 16, 26, 16, 12, 12, 9, 8, 8, 9, 10, 12, 16]

/-- One full period of the configuration (132 values). -/
def VALS : List ℕ := [8, 8, 9, 10, 12, 16, 13, 23, 16, 22, 18, 24, 16, 20, 21, 23, 28, 19, 18, 18, 23, 22, 18, 27, 16, 20, 10, 10, 10, 13, 15, 19, 22, 18, 25, 18, 19, 23, 23, 20, 21, 22, 30, 19, 22, 21, 20, 28, 19, 16, 14, 9, 13, 12, 13, 14, 16, 23, 15, 19, 16, 26, 16, 12, 12, 9, 8, 8, 9, 10, 12, 16, 13, 23, 16, 22, 18, 24, 16, 20, 21, 23, 28, 19, 18, 18, 23, 22, 18, 27, 16, 20, 10, 10, 10, 13, 15, 19, 22, 18, 25, 18, 19, 23, 23, 20, 21, 22, 30, 19, 22, 21, 20, 28, 19, 16, 14, 9, 13, 12, 13, 14, 16, 23, 15, 19, 16, 26, 16, 12, 12, 9]

theorem vals_chk : seqChk popB VALS BP12 = true ∧ seqChk popB DATA BP12 = true := by
  decide +kernel

theorem vals_len : VALS.length = 132 := by decide +kernel
theorem data_len : DATA.length = 72 := by decide +kernel

theorem vals (i : ℕ) (hi : i < 132) : a i = VALS.getD i 0 := by
  rw [a, pop_rep (rep_brun repP12 i)]
  exact seqChk_spec _ VALS _ vals_chk.1 i (by rw [vals_len]; exact hi)

theorem a_values : ∀ i, i < 72 → a i = DATA.getD i 0 := by
  intro i hi
  rw [a, pop_rep (rep_brun repP12 i)]
  exact seqChk_spec _ DATA _ vals_chk.2 i (by rw [data_len]; exact hi)

/-- Period `66`. -/
theorem a_period (n : ℕ) : a (n + 66) = a n :=
  metric_shift (by norm_num) periodP12 Finset.card VALS vals_len vals (by decide +kernel) n

/-- `66` is the least period. -/
theorem a_least : ∀ q, 0 < q → q < 66 → ¬ ∀ n, a (n + q) = a n := by
  intro q h1 h2
  have hq : ∀ q, q < 66 → 0 < q → periodOK VALS q = false := by decide +kernel
  exact metric_not_shift (by norm_num) periodP12 Finset.card VALS vals_len vals (hq q h2 h1)


/-- "The sequence begins (from offset 0) with its lexicographically earliest rotation". -/
theorem a_lex : ∀ r, r < 66 → ¬ (VALS.take 66).rotate r < VALS.take 66 := by decide +kernel

/-- The sum over one period is 1170, so the mean is 1170/66 (the comment's rounded mean). -/
theorem a_sum : ((List.range 66).map a).sum = 1170 := by
  rw [show ((List.range 66).map a) = (List.range 66).map (fun i => VALS.getD i 0) from
    List.map_congr_left (fun i hi => vals i (by have := List.mem_range.mp hi; omega))]
  decide

/-- "All integers in range [8,30] occur except 11, 17 and 29" (and no other value occurs). -/
theorem a_range (v : ℕ) : (∃ n, a n = v) ↔ 8 ≤ v ∧ v ≤ 30 ∧ v ≠ 11 ∧ v ≠ 17 ∧ v ≠ 29 := by
  have hs : ∀ n, a n = VALS.getD (n % 132) 0 := fun n => by
    rw [show a n = a (n % 132) by rw [a, a, ← trun_mod periodP12], vals _ (Nat.mod_lt _ (by norm_num))]
  have key : ∀ v, (∃ i, i < 132 ∧ VALS.getD i 0 = v) ↔ 8 ≤ v ∧ v ≤ 30 ∧ v ≠ 11 ∧ v ≠ 17 ∧ v ≠ 29 := by
    intro v
    constructor
    · rintro ⟨i, hi, rfl⟩
      have : ∀ i, i < 132 → 8 ≤ VALS.getD i 0 ∧ VALS.getD i 0 ≤ 30 ∧ VALS.getD i 0 ≠ 11 ∧
        VALS.getD i 0 ≠ 17 ∧ VALS.getD i 0 ≠ 29 := by decide +kernel
      exact this i hi
    · rintro ⟨h1, h2, h3, h4, h5⟩
      have : ∀ v, v < 31 → 8 ≤ v → v ≠ 11 → v ≠ 17 → v ≠ 29 →
          (List.range 132).any (fun i => VALS.getD i 0 == v) = true := by
        decide +kernel
      obtain ⟨i, hi, he⟩ := List.any_eq_true.mp (this v (by omega) h1 h3 h4 h5)
      exact ⟨i, List.mem_range.mp hi, beq_iff_eq.mp he⟩
  rw [← key]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨n % 132, Nat.mod_lt _ (by norm_num), (hs n).symm⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by rw [hs, Nat.mod_eq_of_lt hi]⟩

end OeisA179412
