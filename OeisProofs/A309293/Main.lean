import OeisProofs.A309293.Defs
import OeisProofs.Tiling.Cycle
import Mathlib.Data.List.GetD

/-!
# A309293: the cycle (kernel computations with `decide +kernel`, no `native_decide`)

The fast model (`OeisProofs.Tiling.Fast`) runs in the box `B1`; `go_rep` transfers its results to
the faithful model.
-/

set_option maxRecDepth 200000

namespace OeisA309293

open Tiling

/-- The box. -/
def B1 : Box := ⟨14, 11, 5, 6, 9⟩

theorem start_eq : start = st0 0 1 := rfl

theorem rep0 : Rep B1 start (fs0 B1 0 1) := rep_init B1 0 1 (by decide) (by decide) (by decide)

/-- The OEIS terms `a(0..67)`. -/
def vals : List ℕ :=
  [0, 1, 2, 3, 4, 5, 4, 5, 6, 7, 8, 9, 10, 11, 12, 11, 10, 11, 12, 13,
    14, 15, 14, 15, 16, 17, 18, 19, 20, 21, 20, 19, 18, 17, 16, 15, 14, 13, 14, 13,
    12, 11, 10, 9, 10, 11, 12, 13, 14, 15, 16, 17, 16, 15, 16, 17, 18, 17, 16, 17,
    18, 19, 18, 17, 16, 15, 14, 15]

theorem chk_vals : chk B1 tr vals (fs0 B1 0 1) = true := by decide +kernel

/-- The terms `a(0..67)` as listed on the OEIS (b-file / DATA). -/
theorem a309293_values : (List.range 68).map a309293 = vals :=
  values_of_chk rep0 chk_vals

theorem ret_go : retAll B1 tr [(0, 1, 28292)] = true := by decide +kernel

/-- After 28292 moves all tiles are white again and the ant is back on the starting tile with
the starting heading. -/
theorem a309293_return : run tr start 28292 = start := by
  have h := of_retAll ret_go (by decide) (by decide) (0, 1, 28292) (List.mem_singleton.mpr rfl)
  dsimp only at h
  rw [start_eq]; exact h

/-- The whole configuration is periodic with period 28292. -/
theorem a309293_state_periodic (n : ℕ) : run tr start (n + 28292) = run tr start n :=
  run_periodic a309293_return n

/-- **The formula `a(n + 28292) = a(n)`.** -/
theorem a309293_periodic (n : ℕ) : a309293 (n + 28292) = a309293 n := by
  unfold a309293; rw [a309293_state_periodic]

theorem min_go : minAll B1 tr [(0, 1, 28292)] = true := by decide +kernel

/-- 28292 is the least period of the configuration. -/
theorem a309293_minimal (j : ℕ) (h0 : 0 < j) (hj : j < 28292) : run tr start j ≠ start := by
  have h := of_minAll min_go (by simp [B1]) (by decide) (by decide) (0, 1, 28292)
    (List.mem_singleton.mpr rfl)
  dsimp only at h
  rw [start_eq]; exact h j h0 hj

theorem max_go : go2 B1 tr (fun a _ => decide (a.c ≤ 174)) 28291 (fs0 B1 0 1) (fs0 B1 0 1) = true := by
  decide +kernel

theorem at8148 : (go B1 tr 8148 (fs0 B1 0 1)).map FS.c = some 174 := by decide +kernel

/-- **The comment "The maximum term in the cycle is a(8148)=174".** -/
theorem a309293_max : (∀ n, a309293 n ≤ 174) ∧ a309293 8148 = 174 := by
  constructor
  · intro n
    have hp : ∀ k m, a309293 (m + k * 28292) = a309293 m := by
      intro k m; unfold a309293; rw [run_periodic_mul a309293_return]
    have e : n = n % 28292 + (n / 28292) * 28292 := by omega
    rw [e, hp]
    obtain ⟨a, b, ra, -, hab⟩ := go2_spec 28291 max_go rep0 rep0 (n % 28292)
      (by have := Nat.mod_lt n (show 0 < 28292 by omega); omega)
    simp only [decide_eq_true_eq] at hab
    unfold a309293; rw [← ra.2.2.2.2.2.2.1]; exact hab
  · have h8 := at8148
    rcases h : go B1 tr 8148 (fs0 B1 0 1) with _ | e
    · rw [h] at h8; simp at h8
    · rw [h] at h8
      simp only [Option.map_some, Option.some.injEq] at h8
      have r := go_rep 8148 rep0 h
      unfold a309293; rw [← r.2.2.2.2.2.2.1, h8]

end OeisA309293
