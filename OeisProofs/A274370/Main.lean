import OeisProofs.A255938.Main

/-!
# Classic Langton's ant: A274370, A261990, A102358 (and A102369)

All on top of the A255938 / A274369 development (`OeisProofs/A255938`): `S n` is the classic ant
(`step 3`: right on white, left on black) after `n` moves from the empty grid at the origin,
facing west (the convention of A274369/A274370: "the ant looking in negative x-direction").

* **A274370** ("Let the starting square of Langton's ant have coordinates (0, 0), with the ant
  looking in negative x-direction. a(n) is the y-coordinate of the ant after n moves.")
  FORMULA (Andrei Zabolotskii): "a(n+104) = a(n) - 2 for n > 9975." We prove it for all
  `n > 9974` (`a274370_formula`) and that it fails at `n = 9974` (`a274370_sharp`): the page's
  bound is true but not sharp (off by one).
* **A261990** ("Color of the cell Langton's Ant touches on its n-th step before the color is
  changed by the ant; 0=white, 1=black", offset 0). COMMENTS: "The sequence begins repeating at
  the 9977th step, in a cycle of length 104." We prove `a(n+104) = a(n)` for all `n ≥ 9977` and
  that it fails at `n = 9976` (`a(9976) = 1`, `a(10080) = 0`).
* **A102358** ("Finite sequence of iterations at which Langton's Ant passes through the origin",
  keyword fini, full; COMMENTS: "Numbers n such that A274369(n) = A274370(n) = 0"). We prove
  that the ant is at the origin after `n` moves iff `n` is one of the 29 listed terms
  (`a102358_complete`). A102369 (intervals between successive arrivals) is the list of
  differences, hence also complete (`a102369_complete`).

Kernel computations by `decide +kernel` (no `native_decide`), in the box of `OeisProofs/A255938`.
-/

namespace OeisA255938

open Langton

/-! ## A time-aware scan of the fast model -/

/-- Check `ok k e` at times `k, k+1, …, k+n` along the fast run. -/
def scan (B : Box) (tw : ℕ) (ok : ℕ → FS → Bool) : ℕ → ℕ → FS → Bool
  | 0, k, e => ok k e
  | n + 1, k, e => ok k e &&
    match fstep B tw e with
    | some e' => scan B tw ok n (k + 1) e'
    | none => false

theorem scan_spec {B : Box} {tw : ℕ} {ok : ℕ → FS → Bool} : ∀ n k {s : Ant} {e : FS},
    scan B tw ok n k e = true → Rep B s e →
    ∀ j ≤ n, ∃ a, Rep B (run tw s j) a ∧ ok (k + j) a = true := by
  intro n
  induction n with
  | zero =>
    intro k s e hg h j hj
    obtain rfl : j = 0 := by omega
    exact ⟨e, h, hg⟩
  | succ n ih =>
    intro k s e hg h j hj
    simp only [scan, Bool.and_eq_true] at hg
    obtain ⟨hok, hg⟩ := hg
    rcases j with _ | j
    · exact ⟨e, h, hok⟩
    rcases hs : fstep B tw e with _ | e'
    · rw [hs] at hg; exact absurd hg (by simp)
    rw [hs] at hg
    rw [run_succ']
    obtain ⟨a, ha, hk⟩ := ih (k + 1) hg (fstep_rep h hs) j (by omega)
    exact ⟨a, ha, by rw [show k + (j + 1) = k + 1 + j by ring]; exact hk⟩

/-! ## The sequences -/

/-- **A274370**: the y-coordinate after `n` moves. -/
def a274370 (n : ℕ) : ℤ := (run 3 (start 2) n).p.2

/-- **A261990**: the colour of the ant's cell after `n` moves, before it is flipped. -/
def a261990 (n : ℕ) : ℕ := if (run 3 (start 2) n).p ∈ (run 3 (start 2) n).blk then 1 else 0

/-- **A102358**: the 29 terms. -/
def a102358 : List ℕ :=
  [0, 4, 8, 16, 52, 60, 96, 140, 184, 276, 368, 376, 384, 392, 428, 436, 472, 656, 660, 3412,
    4144, 4152, 6168, 6764, 8048, 8052, 8056, 8060, 8068]

/-- **A102369** (intervals between successive arrivals at the origin), as stated on the page. -/
def a102369 : List ℕ := List.zipWith (fun a b => b - a) a102358 a102358.tail

set_option maxRecDepth 100000

theorem a274370_values : (List.range 29).map a274370 =
    [0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, -2, -2, -1, -1, 0, 0, -1, -1, -2, -2, -3, -3, -2, -2,
      -1, -1, -2, -2] := by
  decide +kernel

theorem a261990_values : (List.range 40).map a261990 =
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1,
      1, 1, 0, 1, 0, 0, 0, 0, 1] := by
  decide +kernel

/-- The colour bit under the ant. -/
def colB (e : FS) : Bool := e.M.testBit (B1.idx e.px e.py)

def okY (a b : FS) : Bool := b.py + 2 == a.py
def okB (a b : FS) : Bool := colB a == colB b

/-- The computation for A274370 and A261990: times 9974 (`y1`), 10078 (`y2`), then lockstep. -/
def runY : Bool :=
  match go B1 3 9974 e0 with
  | none => false
  | some y1 =>
    match go B1 3 104 y1 with
    | none => false
    | some y2 => y1.py == 15 && y2.py == 15 &&
      match go B1 3 1 y1, go B1 3 1 y2 with
      | some z1, some z2 => go2 B1 3 okY 463 z1 z2 &&
        match go B1 3 1 z1, go B1 3 1 z2 with
        | some w1, some w2 => colB w1 && !colB w2 &&
          match go B1 3 1 w1, go B1 3 1 w2 with
          | some u1, some u2 => go2 B1 3 okB 461 u1 u2
          | _, _ => false
        | _, _ => false
      | _, _ => false

theorem runY_eq : runY = true := by decide +kernel

/-- Origin visits up to time 10438. -/
def okO (k : ℕ) (a : FS) : Bool := (a.px == 23 && a.py == 30) == a102358.contains k

theorem scanO : scan B1 3 okO 10438 0 e0 = true := by decide +kernel

/-- After time 10438 (within one period) `x - y ≥ 22`. -/
def runD : Bool :=
  match go B1 3 10438 e0 with
  | some h => go2 B1 3 (fun a _ => decide (a.py + 15 ≤ a.px)) 103 h h
  | none => false

theorem scanD : runD = true := by decide +kernel

theorem px_of {s : Ant} {e : FS} (hr : Rep B1 s e) : s.p.1 = (e.px : ℤ) - 23 := by
  rw [hr.2.2.1]; rfl
theorem py_of {s : Ant} {e : FS} (hr : Rep B1 s e) : s.p.2 = (e.py : ℤ) - 30 := by
  rw [hr.2.2.1]; rfl

theorem a261990_one_of (n : ℕ) {e : FS} (hr : Rep B1 (S n) e) (hb : colB e = true) :
    a261990 n = 1 := by
  have h : (S n).p ∈ (S n).blk := hr.mem_iff.mpr hb
  show (if (S n).p ∈ (S n).blk then 1 else 0) = 1
  rw [if_pos h]

theorem a261990_zero_of (n : ℕ) {e : FS} (hr : Rep B1 (S n) e) (hb : colB e = false) :
    a261990 n = 0 := by
  have h : (S n).p ∉ (S n).blk := fun h => by rw [hr.mem_iff] at h; simp [colB] at hb; simp [hb] at h
  show (if (S n).p ∈ (S n).blk then 1 else 0) = 0
  rw [if_neg h]

theorem factsY :
    (S 9974).p.2 = -15 ∧ (S 10078).p.2 = -15 ∧
      (∀ j ≤ 463, (S (9975 + j + 104)).p.2 = (S (9975 + j)).p.2 - 2) ∧
      a261990 9976 = 1 ∧ a261990 10080 = 0 ∧
      (∀ j ≤ 461, ((S (9977 + j + 104)).p ∈ (S (9977 + j + 104)).blk ↔
        (S (9977 + j)).p ∈ (S (9977 + j)).blk)) := by
  have h := runY_eq
  unfold runY at h
  rcases h1 : go B1 3 9974 e0 with _ | y1
  · simp [h1] at h
  simp only [h1] at h
  rcases h2 : go B1 3 104 y1 with _ | y2
  · simp [h2] at h
  simp only [h2] at h
  rcases h3 : go B1 3 1 y1 with _ | z1
  · simp [h3] at h
  rcases h4 : go B1 3 1 y2 with _ | z2
  · simp [h3, h4] at h
  simp only [h3, h4] at h
  rcases h5 : go B1 3 1 z1 with _ | w1
  · simp [h5] at h
  rcases h6 : go B1 3 1 z2 with _ | w2
  · simp [h5, h6] at h
  simp only [h5, h6] at h
  rcases h7 : go B1 3 1 w1 with _ | u1
  · simp [h7] at h
  rcases h8 : go B1 3 1 w2 with _ | u2
  · simp [h7, h8] at h
  simp only [h7, h8] at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hy1, hy2⟩, hgy, ⟨hb1, hb2⟩, hgb⟩ := h
  have r1 : Rep B1 (S 9974) y1 := go_rep 9974 rep0 h1
  have r2 : Rep B1 (S 10078) y2 := by have := go_rep 104 r1 h2; rwa [S_add] at this
  have r3 : Rep B1 (S 9975) z1 := by have := go_rep 1 r1 h3; rwa [S_add] at this
  have r4 : Rep B1 (S 10079) z2 := by have := go_rep 1 r2 h4; rwa [S_add] at this
  have r5 : Rep B1 (S 9976) w1 := by have := go_rep 1 r3 h5; rwa [S_add] at this
  have r6 : Rep B1 (S 10080) w2 := by have := go_rep 1 r4 h6; rwa [S_add] at this
  have r7 : Rep B1 (S 9977) u1 := by have := go_rep 1 r5 h7; rwa [S_add] at this
  have r8 : Rep B1 (S 10081) u2 := by have := go_rep 1 r6 h8; rwa [S_add] at this
  refine ⟨by rw [py_of r1, hy1]; norm_num, by rw [py_of r2, hy2]; norm_num, ?_,
    a261990_one_of 9976 r5 hb1, a261990_zero_of 10080 r6 hb2, ?_⟩
  · intro j hj
    obtain ⟨a, b, ra, rb, hab⟩ := go2_spec 463 hgy r3 r4 j hj
    rw [S_add] at ra rb
    rw [show 10079 + j = 9975 + j + 104 by ring] at rb
    simp only [okY, beq_iff_eq] at hab
    rw [py_of ra, py_of rb, ← hab]; push_cast; ring
  · intro j hj
    obtain ⟨a, b, ra, rb, hab⟩ := go2_spec 461 hgb r7 r8 j hj
    rw [S_add] at ra rb
    rw [show 10081 + j = 9977 + j + 104 by ring] at rb
    simp only [okB, beq_iff_eq] at hab
    rw [ra.mem_iff, rb.mem_iff]
    simp only [colB] at hab
    rw [hab]

theorem a274370_S (n : ℕ) : a274370 n = (S n).p.2 := rfl
theorem a261990_S (n : ℕ) : a261990 n = if (S n).p ∈ (S n).blk then 1 else 0 := rfl

/-- **A274370**: `a(n+104) = a(n) - 2` for all `n > 9974`. -/
theorem a274370_formula (n : ℕ) (hn : 9974 < n) : a274370 (n + 104) = a274370 n - 2 := by
  rw [a274370_S, a274370_S]
  by_cases h : n ≤ 10438
  · obtain ⟨j, rfl⟩ : ∃ j, n = 9975 + j := ⟨n - 9975, by omega⟩
    exact factsY.2.2.1 j (by omega)
  · rw [(highway_S n (by omega)).2]; simp; ring

/-- The page's statement (`n > 9975`). -/
theorem a274370_formula_page (n : ℕ) (hn : 9975 < n) : a274370 (n + 104) = a274370 n - 2 :=
  a274370_formula n (by omega)

/-- The formula fails at `n = 9974`: the sharp bound is `n > 9974`. -/
theorem a274370_sharp : a274370 9974 = -15 ∧ a274370 (9974 + 104) = -15 ∧
    a274370 (9974 + 104) ≠ a274370 9974 - 2 := by
  rw [a274370_S, a274370_S, show 9974 + 104 = 10078 from rfl, factsY.1, factsY.2.1]
  norm_num

/-- On the highway the colour under the ant only depends on the phase. -/
theorem colour_phase (k j : ℕ) (hj : j < 104) :
    ((S (10438 + 104 * k + j)).p ∈ (S (10438 + 104 * k + j)).blk ↔
      (run 3 H0 j).p ∈ (run 3 H0 j).blk) := by
  have hper := periods S hdata S_succ 10438 (3, -25) facts.2.2.2.2.2.2 k
  obtain ⟨he, -⟩ := run_equiv 3 hper j (fun i hi => shift_traj hdata _ i (by omega))
  have := (step_equiv 3 he (shift_traj hdata _ j hj)).2
  rw [S_add, run_shift] at this
  rw [this, mem_shift_blk]
  simp [shift]

/-- **A261990**: `a(n+104) = a(n)` for all `n ≥ 9977`. -/
theorem a261990_periodic (n : ℕ) (hn : 9977 ≤ n) : a261990 (n + 104) = a261990 n := by
  rw [a261990_S, a261990_S]
  by_cases h : n ≤ 10438
  · obtain ⟨j, rfl⟩ : ∃ j, n = 9977 + j := ⟨n - 9977, by omega⟩
    rw [if_congr (factsY.2.2.2.2.2 j (by omega)) rfl rfl]
  · obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 104 ∧ n = 10438 + 104 * k + j :=
      ⟨(n - 10438) / 104, (n - 10438) % 104, Nat.mod_lt _ (by omega), by omega⟩
    rw [show 10438 + 104 * k + j + 104 = 10438 + 104 * (k + 1) + j by ring]
    rw [if_congr (colour_phase (k + 1) j hj) rfl rfl, if_congr (colour_phase k j hj) rfl rfl]

/-- It fails at `n = 9976`: the periodic part starts exactly at `n = 9977`. -/
theorem a261990_sharp : a261990 9976 = 1 ∧ a261990 10080 = 0 :=
  ⟨factsY.2.2.2.1, factsY.2.2.2.2.1⟩

/-- On the highway `x - y ≥ 22` and grows. -/
theorem xy_large (n : ℕ) (hn : 10438 ≤ n) : 22 ≤ (S n).p.1 - (S n).p.2 := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 104 ∧ n = 10438 + 104 * k + j :=
    ⟨(n - 10438) / 104, (n - 10438) % 104, Nat.mod_lt _ (by omega), by omega⟩
  have base : 22 ≤ (S (10438 + j)).p.1 - (S (10438 + j)).p.2 := by
    have h := scanD
    unfold runD at h
    rcases hg : go B1 3 10438 e0 with _ | hh
    · rw [hg] at h; simp at h
    rw [hg] at h
    have r := go_rep 10438 rep0 hg
    obtain ⟨a, b, ra, -, hab⟩ := go2_spec 103 h r r j (by omega)
    change Rep B1 (run 3 (S 10438) j) a at ra
    rw [S_add] at ra
    simp only [decide_eq_true_eq] at hab
    rw [px_of ra, py_of ra]; omega
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have := (highway_S (10438 + 104 * k + j) (by omega)).2
    rw [show 10438 + 104 * (k + 1) + j = 10438 + 104 * k + j + 104 by ring, this]
    have ih' := ih (by omega)
    simp only [Prod.fst_add, Prod.snd_add]
    linarith

/-- **A102358 is complete**: the ant is at the origin after `n` moves iff `n` is one of the
29 terms. -/
theorem a102358_complete (n : ℕ) : (S n).p = 0 ↔ n ∈ a102358 := by
  by_cases h : n ≤ 10438
  · obtain ⟨a, ra, hok⟩ := scan_spec 10438 0 scanO rep0 n h
    rw [zero_add] at hok
    simp only [okO, beq_iff_eq] at hok
    change (run 3 (start 2) n).p = 0 ↔ _
    rw [ra.2.2.1]
    have : (B1.cell a.px a.py = 0) ↔ (a.px = 23 ∧ a.py = 30) := by
      simp only [Box.cell, B1, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]; omega
    rw [this, ← List.contains_iff_mem]
    rw [← hok]; simp
  · have hx := xy_large n (by omega)
    have hn : n ∉ a102358 := by simp [a102358]; omega
    simp only [hn, iff_false]
    intro h0; rw [h0] at hx; simp at hx

/-- The same in terms of A274369 and A274370 (the page's comment). -/
theorem a102358_complete' (n : ℕ) : (a274369 n = 0 ∧ a274370 n = 0) ↔ n ∈ a102358 := by
  rw [← a102358_complete, a274369_S, a274370_S, Prod.ext_iff]; rfl

/-- **A102369**: the intervals between successive arrivals at the origin are the 28 listed
values, and there are no further arrivals. -/
theorem a102369_complete : a102369 =
    [4, 4, 8, 36, 8, 36, 44, 44, 92, 92, 8, 8, 8, 36, 8, 36, 184, 4, 2752, 732, 8, 2016, 596,
      1284, 4, 4, 4, 8] ∧ ∀ n, (S n).p = 0 → n ≤ 8068 := by
  refine ⟨by decide, fun n h => ?_⟩
  have := (a102358_complete n).mp h
  simp [a102358] at this; omega

/-- Our transcription of the DATA of A102369 (29 terms, with four consecutive 8s after
`92, 92`), as returned by a summarizing web-fetch tool on 19 Dec 2026. The raw page text was not
read directly, so this list may not be exactly what the page shows. -/
def a102369_page : List ℕ :=
  [4, 4, 8, 36, 8, 36, 44, 44, 92, 92, 8, 8, 8, 8, 36, 8, 36, 184, 4, 2752, 732, 8, 2016, 596,
    1284, 4, 4, 4, 8]

/-- **A possible extra term in the A102369 DATA (not confirmed).** The true intervals
(`a102369`, 28 terms) differ from the transcribed list `a102369_page` (29 terms); its partial sums
would put an arrival at time 400, but the ant is not at the origin after 400 moves (it is there
after 368, 376, 384, 392 and next after 428). This is a statement about the transcription only;
the page itself should be checked by eye. -/
theorem a102369_page_wrong : a102369 ≠ a102369_page ∧ (S 400).p ≠ 0 ∧
    (a102369_page.take 14).sum = 400 := by
  refine ⟨by decide, fun h => ?_, by decide⟩
  have := (a102358_complete 400).mp h
  simp [a102358] at this

end OeisA255938
