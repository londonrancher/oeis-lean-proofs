import OeisProofs.A322290.Defs
import OeisProofs.Tiling.Cycle
import Mathlib.Data.List.GetD

/-!
# A322290: the cycle (kernel computations with `decide +kernel`, no `native_decide`)

The fast model (`OeisProofs.Tiling.Fast`) runs in the box `B1`; `go_rep` transfers its results to
the faithful model.
-/

set_option maxRecDepth 200000

namespace OeisA322290

open Tiling

/-- The box. -/
def B1 : Box := ⟨9, 9, 4, 4, 12⟩

theorem start_eq : start = st0 0 0 := rfl

theorem rep0 : Rep B1 start (fs0 B1 0 0) := rep_init B1 0 0 (by decide) (by decide) (by decide)

/-- The OEIS terms `a(0..276)`. -/
def vals : List ℕ :=
  [0, 1, 2, 3, 4, 3, 4, 5, 6, 7, 6, 7, 8, 9, 10, 11, 10, 9, 8, 7,
    8, 9, 8, 7, 8, 9, 10, 11, 12, 11, 10, 11, 12, 13, 12, 13, 14, 15, 16, 17,
    18, 17, 18, 19, 20, 21, 20, 19, 20, 19, 18, 17, 18, 19, 18, 17, 16, 15, 14, 15,
    16, 15, 14, 15, 16, 17, 18, 17, 16, 15, 14, 13, 14, 13, 12, 11, 10, 11, 10, 9,
    8, 7, 8, 9, 10, 11, 10, 11, 12, 13, 14, 15, 16, 17, 18, 17, 18, 19, 20, 21,
    20, 19, 20, 19, 20, 21, 22, 23, 24, 25, 24, 25, 26, 27, 28, 27, 26, 27, 26, 27,
    28, 27, 26, 25, 24, 25, 24, 23, 22, 21, 20, 19, 18, 17, 18, 17, 16, 15, 14, 15,
    16, 17, 18, 17, 18, 19, 20, 21, 20, 21, 22, 23, 24, 25, 24, 23, 22, 21, 22, 23,
    22, 21, 22, 23, 24, 25, 26, 25, 24, 25, 26, 27, 26, 27, 28, 27, 26, 25, 24, 25,
    24, 23, 22, 21, 20, 19, 20, 19, 18, 17, 18, 19, 18, 17, 16, 15, 14, 15, 16, 15,
    14, 15, 16, 17, 18, 17, 16, 15, 14, 13, 14, 13, 12, 11, 10, 11, 10, 9, 8, 7,
    8, 9, 10, 11, 10, 11, 12, 13, 14, 15, 16, 17, 18, 17, 18, 19, 20, 21, 20, 19,
    20, 19, 20, 21, 20, 19, 18, 17, 18, 17, 16, 15, 14, 13, 12, 13, 12, 13, 14, 13,
    12, 11, 10, 11, 10, 9, 8, 7, 6, 5, 4, 3, 4, 3, 2, 1, 0]

theorem chk_vals : chk B1 tr vals (fs0 B1 0 0) = true := by decide +kernel

/-- The terms `a(0..276)` as listed on the OEIS (b-file / DATA). -/
theorem a322290_values : (List.range 277).map a322290 = vals :=
  values_of_chk rep0 chk_vals

theorem ret_go : retAll B1 tr [(0, 0, 276)] = true := by decide +kernel

/-- After 276 moves all tiles are white again and the ant is back on the starting tile with
the starting heading. -/
theorem a322290_return : run tr start 276 = start := by
  have h := of_retAll ret_go (by decide) (by decide) (0, 0, 276) (List.mem_singleton.mpr rfl)
  dsimp only at h
  rw [start_eq]; exact h

/-- The whole configuration is periodic with period 276. -/
theorem a322290_state_periodic (n : ℕ) : run tr start (n + 276) = run tr start n :=
  run_periodic a322290_return n

/-- **The formula `a(n + 276) = a(n)`.** -/
theorem a322290_periodic (n : ℕ) : a322290 (n + 276) = a322290 n := by
  unfold a322290; rw [a322290_state_periodic]

theorem min_go : minAll B1 tr [(0, 0, 276)] = true := by decide +kernel

/-- 276 is the least period of the configuration. -/
theorem a322290_minimal (j : ℕ) (h0 : 0 < j) (hj : j < 276) : run tr start j ≠ start := by
  have h := of_minAll min_go (by simp [B1]) (by decide) (by decide) (0, 0, 276)
    (List.mem_singleton.mpr rfl)
  dsimp only at h
  rw [start_eq]; exact h j h0 hj

/-- All start states `(type, heading, cycle length)` for which the turning rule is defined. -/
def starts : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 276), (0, 1, 1320), (0, 2, 276), (0, 3, 1320), (0, 4, 276), (0, 5, 1320),
   (0, 6, 276), (0, 7, 1320), (0, 8, 276), (0, 9, 1320), (0, 10, 276), (0, 11, 1320),
   (1, 0, 276), (1, 2, 68), (1, 4, 2092), (1, 6, 276), (1, 8, 68), (1, 10, 2092),
   (2, 0, 68), (2, 2, 2092), (2, 4, 276), (2, 6, 68), (2, 8, 2092), (2, 10, 276),
   (3, 0, 2092), (3, 2, 276), (3, 4, 68), (3, 6, 2092), (3, 8, 276), (3, 10, 68),
   (4, 2, 68), (4, 5, 1320), (4, 8, 2092), (4, 11, 96), (5, 1, 1320), (5, 4, 2092),
   (5, 7, 96), (5, 10, 68), (6, 1, 96), (6, 5, 96), (6, 9, 96), (7, 0, 68),
   (7, 3, 1320), (7, 6, 2092), (7, 9, 96), (8, 2, 2092), (8, 5, 96), (8, 8, 68),
   (8, 11, 1320), (9, 3, 96), (9, 7, 96), (9, 11, 96), (10, 0, 2092), (10, 3, 96),
   (10, 6, 68), (10, 9, 1320), (11, 1, 96), (11, 4, 68), (11, 7, 1320), (11, 10, 2092)]

/-- A state is a legal start when the table is defined for both colours. -/
def valid (t d : ℕ) : Bool := (tr t d false).2.2 != d && (tr t d true).2.2 != d

theorem starts_complete : ∀ t < 12, ∀ d < 12, valid t d = true ↔ (t, d) ∈ starts.map (fun x => (x.1, x.2.1)) := by
  decide

theorem starts_lengths : (∀ x ∈ starts, x.2.2 ∈ [68, 96, 276, 1320, 2092]) ∧
    ∀ P ∈ [68, 96, 276, 1320, 2092], ∃ x ∈ starts, x.2.2 = P := by decide

theorem ret_all : retAll B1 tr starts = true := by decide +kernel

theorem min_all : minAll B1 tr starts = true := by decide +kernel

/-- **The comment on other starting positions.** From every legal start `(t, d)` on any tile of
the tiling (cell `c`), the ant returns to the all-white tiling on its starting tile with its
starting heading after exactly `P` moves, `P ∈ {68, 96, 276, 1320, 2092}`, and not earlier. -/
theorem a322290_all_starts : ∀ x ∈ starts, (∀ c : ℤ × ℤ,
    run tr ⟨∅, c, x.1, x.2.1⟩ x.2.2 = ⟨∅, c, x.1, x.2.1⟩) ∧
    ∀ j, 0 < j → j < x.2.2 → run tr (st0 x.1 x.2.1) j ≠ st0 x.1 x.2.1 := by
  intro x hx
  refine ⟨fun c => cycle_anywhere (of_retAll ret_all (by decide) (by decide) x hx) c, ?_⟩
  have hK : ∀ y ∈ starts, y.1 < B1.K := by decide
  exact of_minAll min_all hK (by decide) (by decide) x hx

theorem a_getD (p : ℕ) (hp : p < 277) : a322290 p = vals.getD p 0 := by
  rw [← a322290_values, List.getD_eq_getElem _ _ (by simpa using hp)]
  simp

/-- 276 is also the least period of the sequence itself: `a(p) ≠ a(0)` for `0 < p < 276`. -/
theorem a322290_least_period (p : ℕ) (h0 : 0 < p) (hp : p < 276) : a322290 p ≠ a322290 0 := by
  rw [a_getD p (by omega), a_getD 0 (by omega)]
  have : ∀ p < 276, 0 < p → vals.getD p 0 ≠ vals.getD 0 0 := by decide
  exact this p hp h0

end OeisA322290
