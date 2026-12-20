import OeisProofs.A308973.Defs
import OeisProofs.Tiling.Fast

/-!
# A308973: the kernel computations (`decide +kernel`, no `native_decide`)

* `runAll_eq`: the fast model run from the empty tiling with the checks listed in `runAll`.
* `canon_*`: one period (12 moves) of the canonical highway state `H0` in the faithful model.
-/

namespace OeisA308973

open Tiling

/-- The box. -/
def B1 : Box := ⟨11, 7, 7, 3, 2⟩

/-- The start in the fast model. -/
def e0 : FS := ⟨7, 3, 0, 2, 0, 0⟩

/-- The highway region (relative to the ant's cell): `0 ≤ (-2) x + 0 y`. -/
def AB (c : ℤ × ℤ) : Bool := decide (0 ≤ (-2) * c.1 + 0 * c.2)

/-- The black tiles in the highway region at time 46, relative to the ant's cell. -/
def pat : List Tile :=
  [(((-1), (-2)), 1), ((0, (-2)), 0), ((0, (-1)), 0)]

/-- The canonical highway state. -/
def H0 : Ant := ⟨pat.toFinset, 0, 1, 3⟩

/-- The black-tile count grows by `6` per 12 moves. -/
def okC (a b : FS) : Bool := b.c == a.c + 6

/-- The whole computation: times 33 (`e1`), 45 (`e2`), 34 (`f1`), 46 (`f2`),
46 (`h`). -/
def runAll : Bool :=
  match go B1 tr 33 e0 with
  | none => false
  | some e1 =>
    match go B1 tr 12 e1 with
    | none => false
    | some e2 => e1.c == 17 && e2.c == 21 &&
      match go B1 tr 1 e1, go B1 tr 1 e2 with
      | some f1, some f2 => go2 B1 tr okC 12 f1 f2 &&
        match go B1 tr 12 f1 with
        | some h => h.px == 4 && h.py == 5 && h.t == 1 && h.d == 3 &&
            checkReg B1 h AB pat 0 11 0 7
        | none => false
      | _, _ => false

theorem runAll_eq : runAll = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_traj : trajOK tr AB 12 H0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_end : (run tr H0 12).p = ((-2), 0) ∧ (run tr H0 12).t = 1 ∧
    (run tr H0 12).d = 3 ∧ (run tr H0 12).blk.card = 9 ∧ H0.blk.card = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem canon_agree : (run tr H0 12).blk.filter (fun x => AB (x.1 - ((-2), 0)) = true) =
    (shift ((-2), 0) H0).blk.filter (fun x => AB (x.1 - ((-2), 0)) = true) := by
  decide +kernel

end OeisA308973
