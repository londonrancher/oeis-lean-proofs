import OeisProofs.A322567.S1_9.Chunks

/-!
# A322567: the kernel computations (`decide +kernel`, no `native_decide`)

* `runAll_eq`: the fast model run from the certified checkpoint at time 255119 with the checks listed in `runAll`.
* `canon_*`: one period (39 moves) of the canonical highway state `H0` in the faithful model.
-/

namespace OeisA322567.S1_9

open Tiling

/-- The highway region (relative to the ant's cell): `0 ≤ 1 x + 1 y`. -/
def AB (c : ℤ × ℤ) : Bool := decide (0 ≤ 1 * c.1 + 1 * c.2)

/-- The black tiles in the highway region at time 256136, relative to the ant's cell. -/
def pat : List Tile :=
  [((0, 0), 3), ((0, 0), 4), ((0, 0), 6), ((0, 1), 2), ((1, (-1)), 1), ((1, (-1)), 2),
   ((1, (-1)), 3), ((1, (-1)), 4), ((1, (-1)), 5), ((1, (-1)), 6), ((1, 1), 1), ((1, 1), 3),
   ((1, 1), 4), ((1, 1), 6), ((2, 0), 1), ((2, 0), 2), ((2, 0), 4), ((2, 0), 6),
   ((2, 1), 6), ((2, 2), 1), ((2, 2), 2), ((2, 2), 5), ((3, 1), 3), ((3, 1), 4),
   ((3, 1), 5)]

/-- The canonical highway state. -/
def H0 : Ant := ⟨pat.toFinset, 0, 6, 8⟩

/-- The black-tile count grows by `13` per 39 moves. -/
def okC (a b : FS) : Bool := b.c == a.c + 13

/-- The whole computation: times 255119 (`e1`), 255158 (`e2`), 255120 (`f1`), 255159 (`f2`),
256136 (`h`). -/
def runAll : Bool :=
  let e1 := E128

    match go B1 tr 39 e1 with
    | none => false
    | some e2 => e1.c == 4249 && e2.c == 4260 &&
      match go B1 tr 1 e1, go B1 tr 1 e2 with
      | some f1, some f2 => go2 B1 tr okC 1016 f1 f2 &&
        match go B1 tr 1016 f1 with
        | some h => h.px == 46 && h.py == 54 && h.t == 6 && h.d == 8 &&
            checkReg B1 h AB pat 0 69 0 59
        | none => false
      | _, _ => false

theorem runAll_eq : runAll = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_traj : trajOK tr AB 39 H0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_end : (run tr H0 39).p = (1, 1) ∧ (run tr H0 39).t = 6 ∧
    (run tr H0 39).d = 8 ∧ (run tr H0 39).blk.card = 38 ∧ H0.blk.card = 25 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem canon_agree : (run tr H0 39).blk.filter (fun x => AB (x.1 - (1, 1)) = true) =
    (shift (1, 1) H0).blk.filter (fun x => AB (x.1 - (1, 1)) = true) := by
  decide +kernel

end OeisA322567.S1_9
