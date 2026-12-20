import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# OEIS A326693, A326694, A326695: Langton's ant with three cell colours

Rules (page COMMENTS, all three entries): "On a white square, turn 90 degrees right, change the
color to black, then move forward one unit. On a black square, turn 90 degrees left, change the
color to gray, then move forward one unit. On a gray square, turn 180 degrees, change the color
to white, then move forward one unit."

* A326693: number of black cells after `n` moves. FORMULA (Rémy Sigrist): "a(n+276) = a(n)".
  COMMENTS: "The complete configuration, including the position and direction of the ant and
  the color of all cells, has period 276."
* A326694: number of gray cells after `n` moves. FORMULA: "a(n+276) = a(n)".
* A326695: "color of the cell the ant moves to at the end of iteration n: 0 for white, 1 for
  black, 2 for gray". FORMULA: "a(n+276) = a(n)".

## Conventions (Jianing Song's PARI program `a326693_1.txt`, linked from the page)

Start on an all-white grid with direction `I = (0, 1)`. At each iteration: read the colour of the
current cell; white: paint black, multiply the direction by `-I`; black: paint gray, multiply by
`I`; gray: paint white, multiply by `-1`; record the numbers of black and gray cells; move; record
the colour of the new cell. A326693(0..276) and A326694(0..276) are the black/gray counts with the
initial 0; A326695(0..275) are the colours of the cells entered, i.e. `A326695(n)` is the colour
under the ant after `n + 1` moves. Here a direction is a vector `(x, y)`; multiplying by `I` maps
it to `(-y, x)`, by `-I` to `(y, -x)`.
-/

namespace OeisA326693

/-- A state: black cells, gray cells, position, direction. -/
structure St where
  blk : Finset (ℤ × ℤ)
  gray : Finset (ℤ × ℤ)
  p : ℤ × ℤ
  d : ℤ × ℤ
deriving DecidableEq

/-- The colour of a cell: 0 white, 1 black, 2 gray. -/
def colour (s : St) (c : ℤ × ℤ) : ℕ := if c ∈ s.blk then 1 else if c ∈ s.gray then 2 else 0

/-- One iteration. -/
def step (s : St) : St :=
  if s.p ∈ s.blk then
    let d' : ℤ × ℤ := (-s.d.2, s.d.1)
    ⟨s.blk.erase s.p, insert s.p s.gray, s.p + d', d'⟩
  else if s.p ∈ s.gray then
    let d' : ℤ × ℤ := -s.d
    ⟨s.blk, s.gray.erase s.p, s.p + d', d'⟩
  else
    let d' : ℤ × ℤ := (s.d.2, -s.d.1)
    ⟨insert s.p s.blk, s.gray, s.p + d', d'⟩

/-- `n` iterations. -/
def run (s : St) : ℕ → St
  | 0 => s
  | n + 1 => step (run s n)

theorem run_add (s : St) (m n : ℕ) : run s (m + n) = run (run s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc]; simp only [run, ih]

/-- The start: all white, at the origin, direction `I`. -/
def start : St := ⟨∅, ∅, 0, (0, 1)⟩

/-- **A326693**: black cells after `n` moves. -/
def a326693 (n : ℕ) : ℕ := (run start n).blk.card

/-- **A326694**: gray cells after `n` moves. -/
def a326694 (n : ℕ) : ℕ := (run start n).gray.card

/-- **A326695**: the colour of the cell entered at iteration `n` (offset 0). -/
def a326695 (n : ℕ) : ℕ := colour (run start (n + 1)) (run start (n + 1)).p

/-- The list of states at times `0, …, n`. -/
def traj : ℕ → St → List St
  | 0, s => [s]
  | n + 1, s => s :: traj n (step s)

theorem run_succ' (s : St) (n : ℕ) : run s (n + 1) = run (step s) n := by
  rw [Nat.add_comm, run_add]; rfl

theorem traj_length : ∀ n s, (traj n s).length = n + 1 := by
  intro n; induction n with
  | zero => intro s; rfl
  | succ n ih => intro s; simp [traj, ih]

theorem traj_get : ∀ n s j (h : j < (traj n s).length), (traj n s)[j] = run s j := by
  intro n; induction n with
  | zero => intro s j h; simp [traj] at h; subst h; rfl
  | succ n ih =>
    intro s j h
    rcases j with _ | j
    · rfl
    · simp only [traj, List.getElem_cons_succ]
      rw [ih, run_succ']

theorem map_traj (f : St → ℕ) (n : ℕ) (s : St) :
    (List.range (n + 1)).map (fun j => f (run s j)) = (traj n s).map f := by
  apply List.ext_getElem (by simp [traj_length])
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [traj_get]

set_option maxRecDepth 100000

/-- DATA of A326693 (`a(0..86)`). -/
theorem a326693_values : (List.range 87).map a326693 =
    [0, 1, 2, 3, 4, 3, 4, 5, 6, 6, 5, 4, 3, 4, 3, 2, 1, 0, 0, 0, 1, 2, 2, 1, 0,
    1, 1, 0, 0, 0, 1, 1, 0, 1, 2, 2, 1, 0, 0, 0, 1, 2, 3, 4, 3, 4, 5, 6, 6, 5,
    4, 3, 4, 3, 2, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 2, 2, 1, 0, 1, 2, 2,
    1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0] := by
  rw [show a326693 = fun j => (run start j).blk.card from rfl, map_traj (fun s => s.blk.card)]
  decide +kernel

/-- b-file terms `a(0..99)` of A326694. -/
theorem a326694_values : (List.range 100).map a326694 =
    [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 2, 3, 3, 4, 5, 6, 7, 6, 5, 5, 5, 4, 5, 6,
    6, 5, 6, 5, 4, 4, 3, 4, 4, 4, 3, 4, 5, 4, 3, 3, 3, 3, 3, 4, 4, 4, 4, 3, 4,
    5, 6, 6, 7, 8, 9, 10, 9, 8, 8, 7, 8, 8, 7, 8, 7, 6, 6, 6, 5, 6, 7, 7, 7, 6,
    7, 8, 7, 6, 6, 5, 6, 6, 5, 6, 5, 4, 4, 4, 4, 4, 5, 5, 4, 5, 4, 3, 3, 4, 5] := by
  rw [show a326694 = fun j => (run start j).gray.card from rfl, map_traj (fun s => s.gray.card)]
  decide +kernel

/-- b-file terms `a(0..90)` of A326695. -/
theorem a326695_values : (List.range 91).map a326695 =
    [0, 0, 0, 1, 0, 0, 0, 2, 1, 1, 1, 0, 1, 1, 1, 1, 2, 2, 0, 0, 2, 1, 1, 0, 2,
    1, 2, 2, 0, 2, 1, 0, 0, 2, 1, 1, 2, 2, 0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 1, 1,
    0, 1, 1, 1, 1, 2, 2, 0, 2, 1, 0, 2, 1, 2, 2, 0, 0, 2, 1, 1, 0, 0, 2, 1, 1,
    2, 2, 0, 2, 1, 0, 2, 1, 2, 2, 0, 0, 0, 0, 1, 0] := by
  have : (List.range 91).map a326695 =
      ((List.range 92).map (fun j => colour (run start j) (run start j).p)).tail := by
    simp [List.range_succ_eq_map, a326695]
  rw [this, map_traj (fun s => colour s s.p)]
  decide +kernel

/-- After 276 iterations the whole configuration is back to the start. -/
theorem return276 : run start 276 = start := by decide +kernel

theorem state_periodic (n : ℕ) : run start (n + 276) = run start n := by
  rw [Nat.add_comm, run_add, return276]

/-- **The comment**: the complete configuration has period 276, and no smaller period. -/
theorem config_period : (∀ n, run start (n + 276) = run start n) ∧
    ∀ j, 0 < j → j < 276 → run start j ≠ start := by
  refine ⟨state_periodic, fun j h0 hj heq => ?_⟩
  have hall : ((traj 275 start).map (fun s => s.blk.card + s.gray.card)).tail.all
      (fun x => decide (0 < x)) = true := by decide +kernel
  have hlen := traj_length 275 start
  have hj' : j < (traj 275 start).length := by omega
  have hg := traj_get 275 start j hj'
  rw [heq] at hg
  rw [List.all_eq_true] at hall
  have hmem : ((traj 275 start).map (fun s => s.blk.card + s.gray.card)).tail[j - 1]'(by
      simp [hlen]; omega) ∈ ((traj 275 start).map (fun s => s.blk.card + s.gray.card)).tail :=
    List.getElem_mem _
  have := hall _ hmem
  simp only [List.getElem_tail, List.getElem_map, show j - 1 + 1 = j by omega, hg] at this
  simp [start] at this

/-- **A326693: `a(n+276) = a(n)`.** -/
theorem a326693_periodic (n : ℕ) : a326693 (n + 276) = a326693 n := by
  unfold a326693; rw [state_periodic]

/-- **A326694: `a(n+276) = a(n)`.** -/
theorem a326694_periodic (n : ℕ) : a326694 (n + 276) = a326694 n := by
  unfold a326694; rw [state_periodic]

/-- **A326695: `a(n+276) = a(n)`.** -/
theorem a326695_periodic (n : ℕ) : a326695 (n + 276) = a326695 n := by
  unfold a326695; rw [show n + 276 + 1 = n + 1 + 276 by ring, state_periodic]

end OeisA326693
