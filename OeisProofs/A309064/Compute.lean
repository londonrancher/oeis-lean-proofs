import OeisProofs.A309064.Chunks

/-!
# A309064: the kernel computations (`decide +kernel`, no `native_decide`)

* `runAll_eq`: the fast model run from the certified checkpoint at time 96420 with the checks listed in `runAll`.
* `canon_*`: one period (1025 moves) of the canonical highway state `H0` in the faithful model.
-/

namespace OeisA309064

open Tiling

/-- The highway region (relative to the ant's cell): `0 ≤ 3 x + 1 y`. -/
def AB (c : ℤ × ℤ) : Bool := decide (0 ≤ 3 * c.1 + 1 * c.2)

/-- The black tiles in the highway region at time 97456, relative to the ant's cell. -/
def pat : List Tile :=
  [((0, 0), 4), ((0, 0), 6), ((0, 1), 2), ((0, 1), 5), ((0, 1), 6), ((0, 2), 1),
   ((0, 2), 2), ((0, 2), 4), ((0, 2), 5), ((0, 3), 2), ((0, 3), 5), ((1, (-1)), 6),
   ((1, 0), 1), ((1, 0), 2), ((1, 0), 5), ((1, 1), 2), ((1, 1), 3), ((1, 1), 4),
   ((1, 1), 5), ((1, 1), 6), ((1, 2), 1), ((1, 2), 2), ((1, 2), 3), ((1, 2), 6),
   ((2, (-1)), 2), ((2, (-1)), 4), ((2, (-1)), 5), ((2, 0), 4), ((2, 0), 5), ((2, 0), 6),
   ((2, 1), 2), ((2, 1), 3), ((2, 2), 1), ((2, 2), 3), ((2, 2), 4), ((2, 2), 5),
   ((2, 2), 6), ((2, 3), 3), ((2, 3), 5), ((2, 3), 6), ((3, (-1)), 1), ((3, 0), 5),
   ((3, 1), 1), ((3, 1), 6), ((3, 2), 4), ((3, 2), 6), ((3, 3), 1), ((3, 3), 5),
   ((3, 4), 2), ((3, 4), 5), ((4, 1), 2), ((4, 1), 4), ((4, 1), 5), ((4, 2), 1),
   ((4, 2), 3), ((4, 2), 4), ((4, 3), 1), ((4, 3), 3), ((4, 3), 5), ((5, 1), 1),
   ((5, 2), 5)]

/-- The canonical highway state. -/
def H0 : Ant := ⟨pat.toFinset, 0, 6, 1⟩

/-- The black-tile count grows by `25` per 1025 moves. -/
def okC (a b : FS) : Bool := b.c == a.c + 25

/-- The whole computation: times 96420 (`e1`), 97445 (`e2`), 96421 (`f1`), 97446 (`f2`),
97456 (`h`). -/
def runAll : Bool :=
  let e1 := E5

    match go B1 tr 1025 e1 with
    | none => false
    | some e2 => e1.c == 694 && e2.c == 717 &&
      match go B1 tr 1 e1, go B1 tr 1 e2 with
      | some f1, some f2 => go2 B1 tr okC 1035 f1 f2 &&
        match go B1 tr 1035 f1 with
        | some h => h.px == 24 && h.py == 18 && h.t == 6 && h.d == 1 &&
            checkReg B1 h AB pat 0 34 0 26
        | none => false
      | _, _ => false

theorem runAll_eq : runAll = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_traj : trajOK tr AB 1025 H0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_end : (run tr H0 1025).p = (3, 1) ∧ (run tr H0 1025).t = 6 ∧
    (run tr H0 1025).d = 1 ∧ (run tr H0 1025).blk.card = 86 ∧ H0.blk.card = 61 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem canon_agree : (run tr H0 1025).blk.filter (fun x => AB (x.1 - (3, 1)) = true) =
    (shift (3, 1) H0).blk.filter (fun x => AB (x.1 - (3, 1)) = true) := by
  decide +kernel

end OeisA309064
