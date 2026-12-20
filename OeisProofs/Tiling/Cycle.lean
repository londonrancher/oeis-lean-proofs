import OeisProofs.Tiling.Fast

/-!
# Periodic (cyclic) tiling ants

If the fast model run from the empty tiling returns, after `P` moves, to the empty tiling with
the ant on the starting tile with the starting heading, then the faithful run is periodic with
period `P` (`cycle_of_go`, `run_periodic`). `notStart_of_go2` gives the minimality of `P`:
the state differs from the start at all times `0 < j < P`.
-/

namespace Tiling

/-- The starting state on the empty tiling. -/
def st0 (t d : ℕ) : Ant := ⟨∅, 0, t, d⟩

theorem rep_empty_eq {B : Box} {s : Ant} {t d c : ℕ}
    (h : Rep B s ⟨B.OX, B.OY, t, d, 0, c⟩) : s = st0 t d := by
  obtain ⟨hx, hy, hp, ht, htK, hd, hc, hm⟩ := h
  have hb : s.blk = ∅ := by
    ext x
    rw [hm]
    simp
  cases s
  simp only [st0, Ant.mk.injEq] at *
  refine ⟨hb, ?_, ht, hd⟩
  rw [hp]; simp [Box.cell]

/-- A returning fast run gives a returning faithful run. -/
theorem cycle_of_go {B : Box} {tr : Table} {t d P : ℕ} (ht : t < B.K) (hx : B.OX < B.WD)
    (hy : B.OY < B.HT) {e : FS} (hg : go B tr P ⟨B.OX, B.OY, t, d, 0, 0⟩ = some e)
    (he : e.px = B.OX ∧ e.py = B.OY ∧ e.t = t ∧ e.d = d ∧ e.M = 0) :
    run tr (st0 t d) P = st0 t d := by
  have r := go_rep P (rep_init B t d ht hx hy) hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := he
  obtain ⟨px, py, t', d', M, c⟩ := e
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  exact rep_empty_eq r

theorem run_periodic {tr : Table} {s : Ant} {P : ℕ} (h : run tr s P = s) (n : ℕ) :
    run tr s (n + P) = run tr s n := by
  rw [Nat.add_comm, run_add, h]

theorem run_periodic_mul {tr : Table} {s : Ant} {P : ℕ} (h : run tr s P = s) (n k : ℕ) :
    run tr s (n + k * P) = run tr s n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) * P = (n + k * P) + P by ring, run_periodic h, ih]

/-- The test "this fast state is the start state". -/
def isStart (B : Box) (t d : ℕ) (a : FS) : Bool :=
  a.c == 0 && a.px == B.OX && a.py == B.OY && a.t == t && a.d == d

theorem isStart_of_eq {B : Box} {s : Ant} {a : FS} {t d : ℕ} (h : Rep B s a)
    (hs : s = st0 t d) : isStart B t d a = true := by
  obtain ⟨hx, hy, hp, ht, htK, hd, hc, hm⟩ := h
  subst hs
  simp only [st0] at hp ht hd hc
  have hp' : B.cell a.px a.py = B.cell B.OX B.OY := by rw [← hp]; simp [Box.cell]; rfl
  obtain ⟨h1, h2⟩ := B.cell_inj hp'
  simp [isStart, hc, h1, h2, ← ht, ← hd]

/-- Minimality: if a lockstep scan of the times `1, …, n + 1` never sees the start state,
the faithful run differs from the start at those times. -/
theorem notStart_of_go2 {B : Box} {tr : Table} {t d n : ℕ} (ht : t < B.K) (hx : B.OX < B.WD)
    (hy : B.OY < B.HT) {e1 : FS} (h1 : go B tr 1 ⟨B.OX, B.OY, t, d, 0, 0⟩ = some e1)
    (hg : go2 B tr (fun a _ => !isStart B t d a) n e1 e1 = true) :
    ∀ j, 0 < j → j ≤ n + 1 → run tr (st0 t d) j ≠ st0 t d := by
  intro j hj hjn heq
  have r1 := go_rep 1 (rep_init B t d ht hx hy) h1
  obtain ⟨a, b, ra, -, hab⟩ := go2_spec n hg r1 r1 (j - 1) (by omega)
  rw [← run_add, show 1 + (j - 1) = j by omega] at ra
  have := isStart_of_eq ra heq
  simp [this] at hab

end Tiling

namespace Tiling

/-- Check a list of black-tile counts against consecutive fast states. -/
def chk (B : Box) (tr : Table) : List ℕ → FS → Bool
  | [], _ => true
  | [x], e => e.c == x
  | x :: y :: L, e => e.c == x &&
    match fstep B tr e with
    | some e' => chk B tr (y :: L) e'
    | none => false

theorem chk_spec {B : Box} {tr : Table} : ∀ (L : List ℕ) {s : Ant} {e : FS},
    chk B tr L e = true → Rep B s e → ∀ j (hj : j < L.length), (run tr s j).blk.card = L[j] := by
  intro L
  induction L with
  | nil => intro s e _ _ j hj; simp at hj
  | cons x L ih =>
    intro s e hc hr j hj
    have hc0 : e.c = x := by
      cases L with
      | nil => simpa [chk] using hc
      | cons y L => simp only [chk, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1
    rcases j with _ | j
    · simp only [run_zero, List.getElem_cons_zero]; rw [← hr.2.2.2.2.2.2.1, hc0]
    · cases L with
      | nil => simp at hj
      | cons y L =>
        simp only [chk, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨-, hc⟩ := hc
        rcases hs : fstep B tr e with _ | e'
        · rw [hs] at hc; simp at hc
        · rw [hs] at hc
          rw [run_succ']
          simp only [List.getElem_cons_succ]
          exact ih hc (fstep_rep hr hs) j (by simpa using hj)

theorem values_of_chk {B : Box} {tr : Table} {s : Ant} {e : FS} {L : List ℕ}
    (hr : Rep B s e) (hc : chk B tr L e = true) :
    (List.range L.length).map (fun j => (run tr s j).blk.card) = L := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact chk_spec L hc hr j h2

end Tiling

namespace Tiling

theorem cycle_anywhere {tr : Table} {t d P : ℕ} (h : run tr (st0 t d) P = st0 t d) (c : ℤ × ℤ) :
    run tr ⟨∅, c, t, d⟩ P = ⟨∅, c, t, d⟩ := by
  have e : (⟨∅, c, t, d⟩ : Ant) = shift c (st0 t d) := by simp [shift, st0]
  rw [e, run_shift, h]

/-- The fast start state. -/
def fs0 (B : Box) (t d : ℕ) : FS := ⟨B.OX, B.OY, t, d, 0, 0⟩

/-- Every listed start `(t, d, P)` returns after `P` moves. -/
def retAll (B : Box) (tr : Table) (L : List (ℕ × ℕ × ℕ)) : Bool :=
  L.all fun x => decide (x.1 < B.K) &&
    match go B tr x.2.2 (fs0 B x.1 x.2.1) with
    | some e => e.px == B.OX && e.py == B.OY && e.t == x.1 && e.d == x.2.1 && e.M == 0
    | none => false

theorem of_retAll {B : Box} {tr : Table} {L : List (ℕ × ℕ × ℕ)} (h : retAll B tr L = true)
    (hx : B.OX < B.WD) (hy : B.OY < B.HT) :
    ∀ x ∈ L, run tr (st0 x.1 x.2.1) x.2.2 = st0 x.1 x.2.1 := by
  intro x hxL
  unfold retAll at h
  rw [List.all_eq_true] at h
  have hx' := h x hxL
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
  obtain ⟨hK, hg⟩ := hx'
  rcases hgo : go B tr x.2.2 (fs0 B x.1 x.2.1) with _ | e
  · rw [hgo] at hg; simp at hg
  · rw [hgo] at hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hg
    exact cycle_of_go hK hx hy hgo ⟨h1, h2, h3, h4, h5⟩

/-- Every listed start `(t, d, P)` (with `P ≥ 2`) avoids the start state at times `1 … P-1`. -/
def minAll (B : Box) (tr : Table) (L : List (ℕ × ℕ × ℕ)) : Bool :=
  L.all fun x => decide (2 ≤ x.2.2) &&
    match go B tr 1 (fs0 B x.1 x.2.1) with
    | some e1 => go2 B tr (fun a _ => !isStart B x.1 x.2.1 a) (x.2.2 - 2) e1 e1
    | none => false

theorem of_minAll {B : Box} {tr : Table} {L : List (ℕ × ℕ × ℕ)} (h : minAll B tr L = true)
    (hK : ∀ x ∈ L, x.1 < B.K) (hx : B.OX < B.WD) (hy : B.OY < B.HT) :
    ∀ x ∈ L, ∀ j, 0 < j → j < x.2.2 → run tr (st0 x.1 x.2.1) j ≠ st0 x.1 x.2.1 := by
  intro x hxL j hj hjP
  unfold minAll at h
  rw [List.all_eq_true] at h
  have hx' := h x hxL
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
  obtain ⟨h2, hg⟩ := hx'
  rcases hgo : go B tr 1 (fs0 B x.1 x.2.1) with _ | e1
  · rw [hgo] at hg; simp at hg
  · rw [hgo] at hg
    exact notStart_of_go2 (hK x hxL) hx hy hgo hg j hj (by omega)

end Tiling
