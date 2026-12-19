import OeisProofs.A325953.Chunks

/-!
# A325953: the kernel computations

* `runAll_eq`: the fast 3D model (box `[-22, 41] × [-17, 44] × [-23, 20]`) run from the
  certified checkpoint at time 93475 (`Chunks.lean`) to time 94161, with the checks listed in
  `runAll`.
* `canon_*`: one period (28 moves) of the canonical highway state `H0` in the faithful model.

All by `decide +kernel` (no `native_decide`).
-/

namespace OeisA325953

open Langton3

/-- The highway region (relative to the ant): the half-space `z ≥ 0`. -/
def AB (c : V) : Bool := decide (0 ≤ c.2.2)

/-- Black cells in the highway region at time 94161, relative to the ant at `(25, 34, 18)`. -/
def L1 : List V :=
  [(0, -2, 1), (0, -1, 0), (0, -1, 1), (1, -2, 1), (1, -1, 1), (1, 0, 0), (2, -2, 0), (2, -1, 0)]

/-- Blue cells in the highway region at time 94161 (there are no yellow cells there). -/
def L2 : List V := [(0, -3, 0), (1, -3, 0), (1, -1, 0)]

/-- The canonical highway state (frame at time 94161: `fr = +z`, `rt = -y`, `up = +x`). -/
def H0 : Ant3 := patAnt L1 L2 [] (0, 0, 1) (0, -1, 0) (1, 0, 0)

def okC (a b : FS3) : Bool := b.c == a.c + 4

/-- From the checkpoint `E12` at time 93475 (`e1`): times 93503 (`e2`), 93476 (`f1`),
93504 (`f2`), 94161 (`h`). -/
def runAll : Bool :=
  let e1 := E12
    match go3 B3 28 e1 with
    | none => false
    | some e2 => e1.c == 10470 && e2.c == 10473 &&
      match go3 B3 1 e1, go3 B3 1 e2 with
      | some f1, some f2 => f1.c == 10469 && f2.c == 10473 && go3pair B3 okC 685 f1 f2 &&
        match go3 B3 685 f1 with
        | some h => h.x == 47 && h.y == 51 && h.z == 41 && h.f == 4 && h.r == 3 && h.u == 0 &&
            checkReg3 B3 h AB L1 L2 [] 0 64 0 62 41 44
        | none => false
      | _, _ => false

theorem runAll_eq : runAll = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_traj : trajOK AB 28 H0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_end : (run3 H0 28).p = (0, 1, 1) ∧ (run3 H0 28).fr = H0.fr ∧
    (run3 H0 28).rt = H0.rt ∧ (run3 H0 28).up = H0.up ∧
    (run3 H0 28).b1.card = 12 ∧ H0.b1.card = 8 := by decide +kernel

set_option maxRecDepth 100000 in
theorem canon_agree :
    (run3 H0 28).b1.filter (fun c => AB (c - (0, 1, 1)) = true) =
      (shift (0, 1, 1) H0).b1.filter (fun c => AB (c - (0, 1, 1)) = true) ∧
    (run3 H0 28).b2.filter (fun c => AB (c - (0, 1, 1)) = true) =
      (shift (0, 1, 1) H0).b2.filter (fun c => AB (c - (0, 1, 1)) = true) ∧
    (run3 H0 28).b3.filter (fun c => AB (c - (0, 1, 1)) = true) =
      (shift (0, 1, 1) H0).b3.filter (fun c => AB (c - (0, 1, 1)) = true) := by decide +kernel

end OeisA325953
