import OeisProofs.A309166.Defs
import OeisProofs.Tiling.Fast

/-!
# A309166: the kernel computations (`decide +kernel`, no `native_decide`)

* `runAll_eq`: the fast model run from the empty tiling with the checks listed in `runAll`.
* `canon_*`: one period (15 moves) of the canonical highway state `H0` in the faithful model.
-/

namespace OeisA309166

open Tiling

/-- The box. -/
def B1 : Box := ⟨28, 24, 18, 14, 3⟩

/-- The start in the fast model. -/
def e0 : FS := ⟨18, 14, 0, 3, 0, 0⟩

/-- The highway region (relative to the ant's cell): `0 ≤ (-2) x + 0 y`. -/
def AB (c : ℤ × ℤ) : Bool := decide (0 ≤ (-2) * c.1 + 0 * c.2)

/-- The black tiles in the highway region at time 2063, relative to the ant's cell. -/
def pat : List Tile :=
  [(((-2), 1), 1), (((-2), 2), 0), (((-2), 3), 0), (((-2), 3), 1), (((-1), 1), 0), (((-1), 3), 0),
   ((0, 1), 0), ((0, 2), 2), ((0, 3), 0), ((0, 3), 1)]

/-- The canonical highway state. -/
def H0 : Ant := ⟨pat.toFinset, 0, 2, 7⟩

/-- The black-tile count grows by `9` per 15 moves. -/
def okC (a b : FS) : Bool := b.c == a.c + 9

/-- The whole computation: times 2019 (`e1`), 2034 (`e2`), 2020 (`f1`), 2035 (`f2`),
2063 (`h`). -/
def runAll : Bool :=
  match go B1 tr 2019 e0 with
  | none => false
  | some e1 =>
    match go B1 tr 15 e1 with
    | none => false
    | some e2 => e1.c == 235 && e2.c == 242 &&
      match go B1 tr 1 e1, go B1 tr 1 e2 with
      | some f1, some f2 => go2 B1 tr okC 43 f1 f2 &&
        match go B1 tr 43 f1 with
        | some h => h.px == 5 && h.py == 5 && h.t == 2 && h.d == 7 &&
            checkReg B1 h AB pat 0 28 0 24
        | none => false
      | _, _ => false

theorem runAll_eq : runAll = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_traj : trajOK tr AB 15 H0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_end : (run tr H0 15).p = ((-2), 0) ∧ (run tr H0 15).t = 2 ∧
    (run tr H0 15).d = 7 ∧ (run tr H0 15).blk.card = 19 ∧ H0.blk.card = 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem canon_agree : (run tr H0 15).blk.filter (fun x => AB (x.1 - ((-2), 0)) = true) =
    (shift ((-2), 0) H0).blk.filter (fun x => AB (x.1 - ((-2), 0)) = true) := by
  decide +kernel

end OeisA309166
