import OeisProofs.A309241.Defs
import OeisProofs.Tiling.Cycle
import Mathlib.Data.List.GetD

/-!
# A309241: the cycle (kernel computations with `decide +kernel`, no `native_decide`)

The fast model (`OeisProofs.Tiling.Fast`) runs in the box `B1`; `go_rep` transfers its results to
the faithful model.
-/

set_option maxRecDepth 200000

namespace OeisA309241

open Tiling

/-- The box. -/
def B1 : Box := ⟨6, 7, 3, 3, 6⟩

theorem start_eq : start = st0 0 0 := rfl

theorem rep0 : Rep B1 start (fs0 B1 0 0) := rep_init B1 0 0 (by decide) (by decide) (by decide)

/-- The OEIS terms `a(0..449)`. -/
def vals : List ℕ :=
  [0, 1, 2, 3, 4, 3, 4, 5, 6, 7, 8, 9, 8, 9, 10, 11, 12, 11, 12, 13,
    14, 15, 16, 15, 14, 13, 12, 11, 10, 11, 10, 9, 8, 7, 8, 9, 10, 11, 12, 13,
    12, 13, 14, 13, 12, 13, 14, 15, 16, 15, 14, 15, 14, 13, 14, 15, 14, 15, 16, 17,
    18, 17, 18, 19, 20, 21, 22, 21, 20, 21, 22, 21, 22, 23, 22, 21, 20, 19, 20, 21,
    20, 19, 20, 19, 18, 17, 16, 15, 14, 15, 16, 17, 18, 17, 18, 19, 20, 21, 22, 23,
    22, 21, 20, 19, 18, 19, 18, 17, 16, 15, 16, 15, 14, 13, 12, 11, 10, 11, 10, 9,
    8, 7, 8, 9, 10, 11, 12, 13, 12, 13, 14, 15, 16, 15, 16, 17, 18, 19, 20, 19,
    18, 17, 16, 15, 14, 15, 16, 17, 18, 17, 18, 19, 20, 21, 22, 23, 22, 23, 24, 25,
    26, 25, 24, 23, 24, 23, 24, 25, 24, 25, 26, 27, 28, 27, 28, 29, 30, 31, 32, 31,
    30, 31, 30, 31, 32, 33, 32, 31, 30, 29, 30, 29, 28, 27, 26, 25, 24, 25, 24, 23,
    22, 21, 22, 23, 24, 25, 26, 27, 26, 25, 24, 23, 22, 23, 22, 21, 20, 19, 20, 19,
    18, 17, 16, 15, 14, 15, 16, 17, 18, 17, 18, 19, 20, 21, 22, 23, 22, 23, 24, 25,
    26, 25, 26, 27, 28, 29, 30, 29, 28, 27, 26, 25, 24, 25, 24, 23, 22, 21, 22, 23,
    24, 25, 26, 27, 26, 27, 28, 27, 26, 27, 28, 29, 30, 29, 28, 29, 28, 27, 28, 29,
    28, 27, 26, 25, 24, 25, 24, 23, 22, 21, 22, 21, 20, 21, 22, 21, 22, 23, 22, 21,
    20, 19, 20, 21, 20, 19, 20, 19, 18, 17, 16, 15, 14, 15, 16, 17, 18, 17, 18, 19,
    20, 21, 22, 23, 22, 21, 20, 19, 18, 19, 18, 17, 16, 15, 16, 15, 14, 13, 12, 11,
    10, 11, 10, 9, 8, 7, 8, 9, 10, 11, 12, 13, 12, 13, 14, 15, 16, 15, 16, 17,
    18, 19, 20, 19, 18, 17, 16, 15, 14, 15, 16, 17, 18, 17, 18, 19, 20, 21, 22, 23,
    22, 23, 24, 25, 26, 25, 24, 23, 24, 23, 24, 25, 24, 23, 22, 21, 20, 21, 20, 19,
    18, 17, 18, 17, 16, 17, 16, 17, 18, 19, 18, 17, 16, 15, 16, 15, 14, 13, 12, 11,
    10, 11, 10, 9, 8, 7, 8, 9, 10, 11, 12, 13, 12, 11, 10, 9, 8, 9, 8, 7,
    6, 5, 6, 5, 4, 3, 2, 1, 0, 1]

theorem chk_vals : chk B1 tr vals (fs0 B1 0 0) = true := by decide +kernel

/-- The terms `a(0..449)` as listed on the OEIS (b-file / DATA). -/
theorem a309241_values : (List.range 450).map a309241 = vals :=
  values_of_chk rep0 chk_vals

theorem ret_go : retAll B1 tr [(0, 0, 448)] = true := by decide +kernel

/-- After 448 moves all tiles are white again and the ant is back on the starting tile with
the starting heading. -/
theorem a309241_return : run tr start 448 = start := by
  have h := of_retAll ret_go (by decide) (by decide) (0, 0, 448) (List.mem_singleton.mpr rfl)
  dsimp only at h
  rw [start_eq]; exact h

/-- The whole configuration is periodic with period 448. -/
theorem a309241_state_periodic (n : ℕ) : run tr start (n + 448) = run tr start n :=
  run_periodic a309241_return n

/-- **The formula `a(n + 448) = a(n)`.** -/
theorem a309241_periodic (n : ℕ) : a309241 (n + 448) = a309241 n := by
  unfold a309241; rw [a309241_state_periodic]

theorem min_go : minAll B1 tr [(0, 0, 448)] = true := by decide +kernel

/-- 448 is the least period of the configuration. -/
theorem a309241_minimal (j : ℕ) (h0 : 0 < j) (hj : j < 448) : run tr start j ≠ start := by
  have h := of_minAll min_go (by simp [B1]) (by decide) (by decide) (0, 0, 448)
    (List.mem_singleton.mpr rfl)
  dsimp only at h
  rw [start_eq]; exact h j h0 hj

theorem a_getD (p : ℕ) (hp : p < 450) : a309241 p = vals.getD p 0 := by
  rw [← a309241_values, List.getD_eq_getElem _ _ (by simpa using hp)]
  simp

/-- 448 is the least period of the sequence itself. -/
theorem a309241_least_period (p : ℕ) (h0 : 0 < p) (hp : p < 448) : a309241 p ≠ a309241 0 := by
  rw [a_getD p (by omega), a_getD 0 (by omega)]
  have : ∀ p < 448, 0 < p → vals.getD p 0 ≠ vals.getD 0 0 := by decide
  exact this p hp h0

/-- The maximum within the cycle is 33, reached at `n = 185` (the page's illustration). -/
theorem a309241_max : (∀ n, a309241 n ≤ 33) ∧ a309241 185 = 33 := by
  refine ⟨fun n => ?_, by rw [a_getD 185 (by omega)]; decide⟩
  have hb : ∀ p < 448, vals.getD p 0 ≤ 33 := by decide
  have e : n = n % 448 + (n / 448) * 448 := by omega
  have hp : ∀ k m, a309241 (m + k * 448) = a309241 m := by
    intro k m; unfold a309241; rw [run_periodic_mul a309241_return]
  rw [e, hp, a_getD _ (by omega)]
  exact hb _ (Nat.mod_lt _ (by omega))

end OeisA309241
