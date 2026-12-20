import OeisProofs.A325631.Defs
import OeisProofs.Tiling.Fast

/-!
# A325631: the kernel computations (`decide +kernel`, no `native_decide`)

* `runAll_eq`: the fast model run from the empty tiling with the checks listed in `runAll`.
* `canon_*`: one period (51 moves) of the canonical highway state `H0` in the faithful model.
-/

namespace OeisA325631

open Tiling

/-- The box. -/
def B1 : Box := ⟨24, 11, 6, 7, 3⟩

/-- The start in the fast model. -/
def e0 : FS := ⟨6, 7, 0, 3, 0, 0⟩

/-- The highway region (relative to the ant's cell): `0 ≤ 2 x + 0 y`. -/
def AB (c : ℤ × ℤ) : Bool := decide (0 ≤ 2 * c.1 + 0 * c.2)

/-- The black tiles in the highway region at time 1153, relative to the ant's cell. -/
def pat : List Tile :=
  [((0, (-2)), 1), ((0, (-2)), 2), ((0, (-1)), 2), ((0, 0), 1), ((0, 0), 2), ((1, (-1)), 2),
   ((1, 0), 0), ((1, 0), 1), ((1, 1), 0), ((2, (-1)), 1), ((2, (-1)), 2), ((2, 0), 0),
   ((2, 0), 2), ((3, 0), 0), ((3, 0), 1)]

/-- The canonical highway state. -/
def H0 : Ant := ⟨pat.toFinset, 0, 0, 0⟩

/-- The black-tile count grows by `11` per 51 moves. -/
def okC (a b : FS) : Bool := b.c == a.c + 11

/-- The whole computation: times 1107 (`e1`), 1158 (`e2`), 1108 (`f1`), 1159 (`f2`),
1153 (`h`). -/
def runAll : Bool :=
  match go B1 tr 1107 e0 with
  | none => false
  | some e1 =>
    match go B1 tr 51 e1 with
    | none => false
    | some e2 => e1.c == 129 && e2.c == 138 &&
      match go B1 tr 1 e1, go B1 tr 1 e2 with
      | some f1, some f2 => go2 B1 tr okC 45 f1 f2 &&
        match go B1 tr 45 f1 with
        | some h => h.px == 17 && h.py == 4 && h.t == 0 && h.d == 0 &&
            checkReg B1 h AB pat 0 24 0 11
        | none => false
      | _, _ => false

theorem runAll_eq : runAll = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_traj : trajOK tr AB 51 H0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_end : (run tr H0 51).p = (2, 0) ∧ (run tr H0 51).t = 0 ∧
    (run tr H0 51).d = 0 ∧ (run tr H0 51).blk.card = 26 ∧ H0.blk.card = 15 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem canon_agree : (run tr H0 51).blk.filter (fun x => AB (x.1 - (2, 0)) = true) =
    (shift (2, 0) H0).blk.filter (fun x => AB (x.1 - (2, 0)) = true) := by
  decide +kernel

end OeisA325631
