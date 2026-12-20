import OeisProofs.A255938.Defs
import OeisProofs.Langton.Fast

/-!
# A255938 / A274369: the kernel computations

* `runAll_eq`: the fast model (box `[-23, 23] × [-30, 30]`) run from the empty grid (ant facing
  west, the A274369 convention) for 10438 moves, with the checks listed in `runAll`.
* `canon_*`: one period (104 moves) of the canonical highway state `H0` in the faithful model.

All by `decide +kernel` (no `native_decide`).
-/

namespace OeisA255938

open Langton

/-- The box: `x ∈ [-23, 23]`, `y ∈ [-30, 30]`. -/
def B1 : Box := ⟨47, 61, 23, 30⟩

/-- The empty grid, ant at the origin facing west. -/
def e0 : FS := ⟨23, 30, 2, 0, 0⟩

/-- The highway region (relative to the ant): the half-plane `x - y ≥ -6`. -/
def AB (c : ℤ × ℤ) : Bool := decide (-6 ≤ c.1 - c.2)

/-- The black cells in the highway region at time 10438, relative to the ant at `(3, -25)`. -/
def pat : List (ℤ × ℤ) :=
  [(-6, 0), (-5, -1), (-4, -2), (-4, -1), (-4, 0), (-4, 1), (-4, 2), (-3, -2), (-3, -1), (-3, 0),
   (-3, 3), (-2, -1), (-2, 1), (-2, 2), (-2, 3), (-1, 1), (-1, 2), (-1, 3), (-1, 5), (0, 1),
   (0, 2), (0, 3), (0, 4), (1, 2), (1, 3)]

/-- The canonical highway state: the ant at the origin facing east on `pat`. -/
def H0 : Ant := ⟨pat.toFinset, 0, 0⟩

/-- The x-coordinate moves by `+2` per 104 moves. -/
def okX (a b : FS) : Bool := b.px == a.px + 2

/-- The black-cell count grows by `12` per 104 moves. -/
def okC (a b : FS) : Bool := b.c == a.c + 12

/-- The whole computation: times 9975 (`e1`), 10079 (`e2`), 9976 (`f1`), 10080 (`f2`),
9977 (`g1`), 10081 (`g2`), 10438 (`h`). -/
def runAll : Bool :=
  match go B1 3 9975 e0 with
  | none => false
  | some e1 =>
    match go B1 3 104 e1 with
    | none => false
    | some e2 => e1.px == 14 && e2.px == 14 &&
      match go B1 3 1 e1, go B1 3 1 e2 with
      | some f1, some f2 => f1.c == 716 && f2.c == 726 && go2 B1 3 okX 462 f1 f2 &&
        match go B1 3 1 f1, go B1 3 1 f2 with
        | some g1, some g2 => go2 B1 3 okC 461 g1 g2 &&
          match go B1 3 461 g1 with
          | some h => h.px == 26 && h.py == 5 && h.d == 0 && checkReg B1 h AB pat 0 47 0 61
          | none => false
        | _, _ => false
      | _, _ => false

theorem runAll_eq : runAll = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_traj : trajOK 3 AB 104 H0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_end : (run 3 H0 104).p = (2, -2) ∧ (run 3 H0 104).d = 0 ∧
    (run 3 H0 104).blk.card = 37 ∧ H0.blk.card = 25 := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_agree : (run 3 H0 104).blk.filter (fun c => AB (c - (2, -2)) = true) =
    (shift (2, -2) H0).blk.filter (fun c => AB (c - (2, -2)) = true) := by decide +kernel

end OeisA255938
