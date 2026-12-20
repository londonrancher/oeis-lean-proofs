import OeisProofs.A326352.Defs

/-!
# A326352: the kernel computations

* `runAll_eq`: the fast two-ant model (box `[-226, 53] × [-231, 25]`) run from the start for
  14687 iterations, with the checks listed in `runAll`.
* `canon*`: one period (104 moves) of each canonical highway state in the faithful one-ant model
  (mirror rule `tw = 1`).

All by `decide +kernel` (no `native_decide`).
-/

namespace OeisA326352

open Langton

/-- The box: `x ∈ [-226, 53]`, `y ∈ [-231, 25]`. -/
def B2 : Box := ⟨280, 257, 226, 231⟩

/-- The start: ants at `(-1, 0)` and `(1, 0)` facing north, empty grid. -/
def e0 : FS2 := ⟨225, 231, 1, 227, 231, 1, 0, 0⟩

/-- Highway region of ant 1 (relative to the ant): `x ≤ 3`. -/
def AB1 (c : ℤ × ℤ) : Bool := decide (c.1 ≤ 3)

/-- Highway region of ant 2 (relative to the ant): `x ≥ -2`. -/
def AB2 (c : ℤ × ℤ) : Bool := decide (-2 ≤ c.1)

/-- Black cells in ant 1's region at time 14687, relative to ant 1 at `(-221, -225)`. -/
def pat1 : List (ℤ × ℤ) :=
  [(-2, 1), (-2, 2), (-1, -2), (-1, 1), (-1, 2), (-1, 3), (0, -2), (0, -1), (0, 0), (0, 1),
   (0, 2), (0, 4), (1, -2), (1, 0), (1, 1), (1, 2), (1, 4), (1, 5), (2, -3), (2, -2), (2, -1),
   (2, 2), (2, 4), (2, 6), (3, -3), (3, -2), (3, -1), (3, 0), (3, 1), (3, 3), (3, 6), (3, 7)]

/-- Black cells in ant 2's region at time 14687, relative to ant 2 at `(49, -21)`. -/
def pat2 : List (ℤ × ℤ) :=
  [(-2, -5), (-2, -4), (-2, -3), (-2, -2), (-2, -1), (-2, 1), (-2, 4), (-2, 5), (-1, -5),
   (-1, -4), (-1, -3), (-1, 0), (-1, 2), (-1, 4), (0, -4), (0, -1), (0, 0), (0, 1), (0, 2),
   (0, 3), (1, -3), (1, -2), (1, 1), (1, 2)]

/-- Canonical highway states (both ants face east at time 14687). -/
def G1 : Ant := ⟨pat1.toFinset, 0, 0⟩
def G2 : Ant := ⟨pat2.toFinset, 0, 0⟩

/-- The count grows by `24` per 104 iterations. -/
def okC (a b : FS2) : Bool := b.c == a.c + 24

/-- The whole computation: times 14372 (`e1`), 14476 (`e2`), 14373 (`f1`), 14477 (`f2`),
14687 (`h`). -/
def runAll : Bool :=
  match goT B2 1 14372 e0 with
  | none => false
  | some e1 =>
    match goT B2 1 104 e1 with
    | none => false
    | some e2 => e1.c == 2243 && e2.c == 2265 &&
      match goT B2 1 1 e1, goT B2 1 1 e2 with
      | some f1, some f2 => goT2 B2 1 okC 314 f1 f2 &&
        match goT B2 1 314 f1 with
        | some h => h.x1 == 5 && h.y1 == 6 && h.d1 == 0 && h.x2 == 275 && h.y2 == 210 &&
            h.d2 == 0 && checkReg B2 h.f1 AB1 pat1 0 9 0 257 &&
            checkReg B2 h.f2 AB2 pat2 273 280 0 257
        | none => false
      | _, _ => false

theorem runAll_eq : runAll = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon1_traj : trajOK 1 AB1 104 G1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon1_end : (run 1 G1 104).p = (-2, -2) ∧ (run 1 G1 104).d = 0 ∧
    (run 1 G1 104).blk.card = 44 ∧ G1.blk.card = 32 := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon1_agree : (run 1 G1 104).blk.filter (fun c => AB1 (c - (-2, -2)) = true) =
    (shift (-2, -2) G1).blk.filter (fun c => AB1 (c - (-2, -2)) = true) := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon2_traj : trajOK 1 AB2 104 G2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon2_end : (run 1 G2 104).p = (2, -2) ∧ (run 1 G2 104).d = 0 ∧
    (run 1 G2 104).blk.card = 36 ∧ G2.blk.card = 24 := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon2_agree : (run 1 G2 104).blk.filter (fun c => AB2 (c - (2, -2)) = true) =
    (shift (2, -2) G2).blk.filter (fun c => AB2 (c - (2, -2)) = true) := by decide +kernel

end OeisA326352
