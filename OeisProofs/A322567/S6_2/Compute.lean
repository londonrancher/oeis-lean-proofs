import OeisProofs.A322567.S6_2.Chunks

/-!
# A322567: the kernel computations (`decide +kernel`, no `native_decide`)

* `runAll_eq`: the fast model run from the certified checkpoint at time 3328 with the checks listed in `runAll`.
* `canon_*`: one period (39 moves) of the canonical highway state `H0` in the faithful model.
-/

namespace OeisA322567.S6_2

open Tiling

/-- The highway region (relative to the ant's cell): `0 ≤ 1 x + (-1) y`. -/
def AB (c : ℤ × ℤ) : Bool := decide (0 ≤ 1 * c.1 + (-1) * c.2)

/-- The black tiles in the highway region at time 3446, relative to the ant's cell. -/
def pat : List Tile :=
  [(((-1), (-2)), 6), (((-1), (-1)), 1), (((-1), (-1)), 2), (((-1), (-1)), 3), (((-1), (-1)), 4), (((-1), (-1)), 5),
   ((0, (-3)), 6), ((0, (-2)), 1), ((0, (-2)), 2), ((0, (-2)), 3), ((0, (-1)), 6), ((0, 0), 1),
   ((0, 0), 4), ((1, (-3)), 1), ((1, (-3)), 4), ((1, (-3)), 5), ((1, (-3)), 6), ((1, (-2)), 6),
   ((1, (-1)), 1), ((1, (-1)), 2), ((1, (-1)), 4), ((2, (-2)), 2), ((2, (-2)), 3), ((2, (-2)), 5)]

/-- The canonical highway state. -/
def H0 : Ant := ⟨pat.toFinset, 0, 6, 8⟩

/-- The black-tile count grows by `13` per 39 moves. -/
def okC (a b : FS) : Bool := b.c == a.c + 13

/-- The whole computation: times 3328 (`e1`), 3367 (`e2`), 3329 (`f1`), 3368 (`f2`),
3446 (`h`). -/
def runAll : Bool :=
  let e1 := E1

    match go B1 tr 39 e1 with
    | none => false
    | some e2 => e1.c == 512 && e2.c == 523 &&
      match go B1 tr 1 e1, go B1 tr 1 e2 with
      | some f1, some f2 => go2 B1 tr okC 117 f1 f2 &&
        match go B1 tr 117 f1 with
        | some h => h.px == 18 && h.py == 5 && h.t == 6 && h.d == 8 &&
            checkReg B1 h AB pat 0 24 0 18
        | none => false
      | _, _ => false

theorem runAll_eq : runAll = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_traj : trajOK tr AB 39 H0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_end : (run tr H0 39).p = (1, (-1)) ∧ (run tr H0 39).t = 6 ∧
    (run tr H0 39).d = 8 ∧ (run tr H0 39).blk.card = 37 ∧ H0.blk.card = 24 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem canon_agree : (run tr H0 39).blk.filter (fun x => AB (x.1 - (1, (-1))) = true) =
    (shift (1, (-1)) H0).blk.filter (fun x => AB (x.1 - (1, (-1))) = true) := by
  decide +kernel

end OeisA322567.S6_2
