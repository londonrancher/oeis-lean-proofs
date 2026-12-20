import OeisProofs.A268284.Fast
import OeisProofs.Life.Period

/-!
# A268284: the population of the pentadecathlon

OEIS A268284 (offset 0) is defined as "Period 15: repeat {18, 20, 28, 20, 20, 22, 18, 22, 20, 16,
12, 22, 18, 40, 18}". The comment says these are the numbers of living cells of the pentadecathlon
(a period-15 oscillator) in Conway's Game of Life, starting from the phase drawn in the EXAMPLE.

The EXAMPLE's generation 0 has live cells (column, row)
`(4,2),(11,2), (3,3),(4,3),(11,3),(12,3), (2,4),(3,4),(4,4),(11,4),(12,4),(13,4),
(3,5),(4,5),(11,5),(12,5), (4,6),(11,6)`.

* `penta_period : run Penta 15 = Penta`, and `15` is its exact period (`penta_least_period`).
* `a268284_life : ∀ n, (run Penta n).card = a268284 n`: the comment holds for every `n`.
* `penta_gen1`: generation 1 is the EXAMPLE's generation 1.
-/

namespace OeisA268284

open Life OeisA268284.Fast

/-- One period of the sequence. -/
def PER : List ℕ := [18, 20, 28, 20, 20, 22, 18, 22, 20, 16, 12, 22, 18, 40, 18]

/-- A268284, as defined by its NAME. -/
def a268284 (n : ℕ) : ℕ := PER[n % 15]!

def P0 : List C := [(4, 2), (11, 2), (3, 3), (4, 3), (11, 3), (12, 3), (2, 4), (3, 4), (4, 4),
  (11, 4), (12, 4), (13, 4), (3, 5), (4, 5), (11, 5), (12, 5), (4, 6), (11, 6)]

def P1 : List C := [(3, 2), (4, 2), (11, 2), (12, 2), (2, 3), (5, 3), (10, 3), (13, 3), (2, 4),
  (5, 4), (10, 4), (13, 4), (2, 5), (5, 5), (10, 5), (13, 5), (3, 6), (4, 6), (11, 6), (12, 6)]

/-- The pentadecathlon, in the phase of the EXAMPLE. -/
def Penta : Finset C := P0.toFinset

theorem P0_inside : inside P0 = true := by decide +kernel
theorem P0_valid : valid (enc P0) = true := by decide +kernel
theorem rep0 : Rep Penta (enc P0) := rep_enc P0_inside P0_valid

theorem per_chk : goC PER (enc P0) = true := by decide +kernel
theorem stab_chk : stabChk 0 15 (enc P0) = true := by decide +kernel
theorem gen1_chk : go 1 (enc P0) = some (enc P1) := by decide +kernel

theorem penta_gen1 : run Penta 1 = P1.toFinset :=
  rep_unique (go_rep 1 rep0 gen1_chk) (rep_enc (by decide +kernel) (by decide +kernel))

theorem penta_period' : run Penta (0 + 15) = run Penta 0 := (stabChk_spec rep0 stab_chk).1

theorem penta_period : run Penta 15 = Penta := penta_period'

theorem penta_stab : Stab Penta 0 15 := stab_of_eq (by norm_num) penta_period'

/-- `15` is the exact period: no `Stab Penta T q` with `q < 15`. -/
theorem penta_least_period : ∀ T q, Stab Penta T q → 15 ≤ q :=
  stab_least_period penta_period' (stabChk_spec rep0 stab_chk).2.1

theorem a268284_life (n : ℕ) : (run Penta n).card = a268284 n := by
  rw [penta_stab.card_mod n (Nat.zero_le n), Nat.sub_zero, Nat.zero_add]
  have hlt : n % 15 < PER.length := by simp [PER]; omega
  rw [goC_spec PER per_chk rep0 (n % 15) hlt, a268284, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt]
  rfl

end OeisA268284
