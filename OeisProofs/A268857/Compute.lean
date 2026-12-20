import OeisProofs.A268857.Defs
import OeisProofs.A268857.Data
import OeisProofs.Life.Fast

/-!
# A268857: the kernel computations

All by `decide +kernel` (no `native_decide`).

* `run_chk`: the fast model, started from the R-pentomino, runs 1102 generations inside the box,
  has population 118 at generation 1102, and one more generation gives exactly the 116 cells of
  the 25 pieces in `Data.lean`.
* `data_chk`: the populations at generations `0, …, 71` are the DATA of the OEIS entry.
* `ok0`, …, `ok24`, `ps_ok`, `ps_sep`: the per-piece checks (in the faithful model, one
  declaration per piece to bound the kernel's memory) and the pairwise separation checks.
-/

namespace OeisA268857

open Life Life.Fast

def R0 : List C := [(1, 0), (2, 0), (0, 1), (1, 1), (1, 2)]

theorem Rpent_eq : Rpent = R0.toFinset := by decide

/-- All cells of the pieces at generation 1103. -/
def L1103 : List C := (ps.map PD.cells).flatten

def runChk : Bool :=
  match go 1102 (enc R0) with
  | some M => pc 19 M == 118 && fstep M == some (enc L1103)
  | none => false

theorem run_chk : runChk = true := by decide +kernel

theorem R0_inside : inside R0 = true := by decide +kernel
theorem R0_valid : valid (enc R0) = true := by decide +kernel
theorem L1103_inside : inside L1103 = true := by decide +kernel
theorem L1103_valid : valid (enc L1103) = true := by decide +kernel

/-- The DATA shown on the OEIS page, `a(0..71)`. -/
def DATA : List ℕ := [5, 6, 7, 9, 8, 9, 12, 11, 18, 11, 11, 10, 13, 16, 19, 19, 23, 25, 35, 25, 32,
  27, 37, 30, 46, 39, 45, 30, 31, 29, 27, 32, 32, 39, 34, 29, 34, 31, 34, 36, 33, 31, 29, 34, 31,
  42, 37, 36, 45, 48, 64, 45, 60, 50, 67, 58, 66, 68, 72, 72, 79, 75, 80, 67, 69, 73, 65, 56, 61,
  52, 53, 60]

theorem data_chk : goC DATA (enc R0) = true := by decide +kernel

theorem ok0 : pdOK p0 = true := by decide +kernel
theorem ok1 : pdOK p1 = true := by decide +kernel
theorem ok2 : pdOK p2 = true := by decide +kernel
theorem ok3 : pdOK p3 = true := by decide +kernel
theorem ok4 : pdOK p4 = true := by decide +kernel
theorem ok5 : pdOK p5 = true := by decide +kernel
theorem ok6 : pdOK p6 = true := by decide +kernel
theorem ok7 : pdOK p7 = true := by decide +kernel
theorem ok8 : pdOK p8 = true := by decide +kernel
theorem ok9 : pdOK p9 = true := by decide +kernel
theorem ok10 : pdOK p10 = true := by decide +kernel
theorem ok11 : pdOK p11 = true := by decide +kernel
theorem ok12 : pdOK p12 = true := by decide +kernel
theorem ok13 : pdOK p13 = true := by decide +kernel
theorem ok14 : pdOK p14 = true := by decide +kernel
theorem ok15 : pdOK p15 = true := by decide +kernel
theorem ok16 : pdOK p16 = true := by decide +kernel
theorem ok17 : pdOK p17 = true := by decide +kernel
theorem ok18 : pdOK p18 = true := by decide +kernel
theorem ok19 : pdOK p19 = true := by decide +kernel
theorem ok20 : pdOK p20 = true := by decide +kernel
theorem ok21 : pdOK p21 = true := by decide +kernel
theorem ok22 : pdOK p22 = true := by decide +kernel
theorem ok23 : pdOK p23 = true := by decide +kernel
theorem ok24 : pdOK p24 = true := by decide +kernel

theorem ps_ok : ∀ p ∈ ps, pdOK p = true := by
  intro p hp
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20, ok21, ok22, ok23, ok24]

theorem ps_sep : ps.Pairwise fun p q => sepOK p q = true := by decide +kernel

theorem ps_card : (ps.map PD.card).sum = 116 := by decide +kernel

end OeisA268857
