import OeisProofs.Langton.Fast

/-!
# Two Langton's ants

State: black cells, positions and directions of both ants. One iteration (as in the OEIS
program of A326352): both ants read the colour of their cell and turn; then the cells under the
ants are flipped, a cell holding both ants only once; then both ants move.

`highway2`: if the two ants are each in a highway phase, in regions that stay disjoint for ever,
then the black-cell count grows by the sum of the two per-period increments.
-/

namespace Langton

/-- Flip the colour of cell `a`. -/
def flip (a : ℤ × ℤ) (b : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  if a ∈ b then b.erase a else insert a b

theorem mem_flip {a c : ℤ × ℤ} {b : Finset (ℤ × ℤ)} : c ∈ flip a b ↔ (c ∈ b ↔ c ≠ a) := by
  unfold flip
  split_ifs with h
  · simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hne, hc⟩; exact ⟨fun _ => hne, fun _ => hc⟩
    · intro h'
      by_cases hca : c = a
      · subst hca; exact absurd (h'.mp h) (fun h'' => h'' rfl)
      · exact ⟨hca, h'.mpr hca⟩
  · simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | hc)
      · exact ⟨fun h'' => absurd h'' h, fun h'' => absurd rfl h''⟩
      · exact ⟨fun _ h'' => h (h'' ▸ hc), fun _ => hc⟩
    · intro h'
      by_cases hca : c = a
      · exact Or.inl hca
      · exact Or.inr (h'.mpr hca)

theorem card_flip (a : ℤ × ℤ) (b : Finset (ℤ × ℤ)) :
    ((flip a b).card : ℤ) = b.card + if a ∈ b then -1 else 1 := by
  unfold flip
  split_ifs with h
  · rw [Finset.card_erase_of_mem h]
    have : 0 < b.card := Finset.card_pos.mpr ⟨_, h⟩
    push_cast [Nat.cast_sub (by omega : 1 ≤ b.card)]; ring
  · rw [Finset.card_insert_of_notMem h]; push_cast; ring

theorem step_blk (tw : ℕ) (s : Ant) : (step tw s).blk = flip s.p s.blk := by
  unfold step flip; split_ifs <;> rfl

/-- The new direction of an ant. -/
def turn (tw : ℕ) (black : Prop) [Decidable black] (d : ℕ) : ℕ :=
  if black then (d + (4 - tw)) % 4 else (d + tw) % 4

theorem turn_congr (tw : ℕ) {b b' : Prop} [Decidable b] [Decidable b'] (h : b ↔ b') (d : ℕ) :
    turn tw b d = turn tw b' d := by
  unfold turn; exact if_congr h rfl rfl

theorem step_d (tw : ℕ) (s : Ant) : (step tw s).d = turn tw (s.p ∈ s.blk) s.d := by
  unfold step turn; split_ifs <;> rfl

theorem step_p (tw : ℕ) (s : Ant) : (step tw s).p = s.p + dirVec (turn tw (s.p ∈ s.blk) s.d) := by
  unfold step turn; split_ifs <;> rfl

/-- A state with two ants. -/
structure Ant2 where
  blk : Finset (ℤ × ℤ)
  p1 : ℤ × ℤ
  d1 : ℕ
  p2 : ℤ × ℤ
  d2 : ℕ
deriving DecidableEq

/-- One iteration with two ants. -/
def step2 (tw : ℕ) (X : Ant2) : Ant2 :=
  let e1 := turn tw (X.p1 ∈ X.blk) X.d1
  let e2 := turn tw (X.p2 ∈ X.blk) X.d2
  let b := if X.p1 = X.p2 then flip X.p1 X.blk else flip X.p2 (flip X.p1 X.blk)
  ⟨b, X.p1 + dirVec e1, e1, X.p2 + dirVec e2, e2⟩

/-- `n` iterations. -/
def run2 (tw : ℕ) (X : Ant2) : ℕ → Ant2
  | 0 => X
  | n + 1 => step2 tw (run2 tw X n)

theorem run2_succ (tw : ℕ) (X : Ant2) (n : ℕ) : run2 tw X (n + 1) = step2 tw (run2 tw X n) := rfl

theorem run2_add (tw : ℕ) (X : Ant2) (m n : ℕ) : run2 tw X (m + n) = run2 tw (run2 tw X m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, run2_succ, run2_succ, ih]

theorem run2_succ' (tw : ℕ) (X : Ant2) (n : ℕ) : run2 tw X (n + 1) = run2 tw (step2 tw X) n := by
  rw [Nat.add_comm, run2_add]; rfl

/-- The view of ant 1 / ant 2 as a one-ant state. -/
def Ant2.v1 (X : Ant2) : Ant := ⟨X.blk, X.p1, X.d1⟩
def Ant2.v2 (X : Ant2) : Ant := ⟨X.blk, X.p2, X.d2⟩

theorem Equiv.refl (R : ℤ × ℤ → Prop) (s : Ant) : Equiv R s s := ⟨rfl, rfl, fun _ _ => Iff.rfl⟩

theorem Equiv.trans' {R : ℤ × ℤ → Prop} {s t u : Ant} (h1 : Equiv R s t) (h2 : Equiv R t u) :
    Equiv R s u := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem Equiv.mono' {R R' : ℤ × ℤ → Prop} {s t : Ant} (h : Equiv R s t) (hR : ∀ c, R' c → R c) :
    Equiv R' s t := ⟨h.1, h.2.1, h.2.2.mono hR⟩

/-- Two ants in disjoint regions behave like two independent single ants. -/
theorem step2_equiv (tw : ℕ) {R1 R2 : ℤ × ℤ → Prop} (hdis : ∀ c, R1 c → R2 c → False)
    {X : Ant2} {Z1 Z2 : Ant} (h1 : Equiv R1 X.v1 Z1) (h2 : Equiv R2 X.v2 Z2)
    (hp1 : R1 Z1.p) (hp2 : R2 Z2.p) :
    Equiv R1 (step2 tw X).v1 (step tw Z1) ∧ Equiv R2 (step2 tw X).v2 (step tw Z2) ∧
      ((step2 tw X).blk.card : ℤ) = X.blk.card + (if Z1.p ∈ Z1.blk then -1 else 1) +
        (if Z2.p ∈ Z2.blk then -1 else 1) := by
  obtain ⟨e1, f1, a1⟩ := h1
  obtain ⟨e2, f2, a2⟩ := h2
  simp only [Ant2.v1, Ant2.v2] at e1 f1 a1 e2 f2 a2
  have hne : X.p1 ≠ X.p2 := by
    intro h; rw [e1, e2] at h; exact hdis _ hp1 (h ▸ hp2)
  have c1 : X.p1 ∈ X.blk ↔ Z1.p ∈ Z1.blk := by rw [e1]; exact a1 _ hp1
  have c2 : X.p2 ∈ X.blk ↔ Z2.p ∈ Z2.blk := by rw [e2]; exact a2 _ hp2
  have hb : (step2 tw X).blk = flip X.p2 (flip X.p1 X.blk) := by
    simp only [step2, hne, ↓reduceIte]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Ant2.v1, step2, step_p, e1, f1]; congr 2
    exact turn_congr _ (by rw [e1] at c1; exact c1) _
  · simp only [Ant2.v1, step2, step_d, f1]; exact turn_congr _ c1 _
  · intro c hc
    simp only [Ant2.v1, hb, step_blk, mem_flip]
    have hc2 : c ≠ X.p2 := by intro h; rw [h, e2] at hc; exact hdis _ hc hp2
    rw [a1 c hc, e1]; simp [hc2]
  · simp only [Ant2.v2, step2, step_p, e2, f2]; congr 2
    exact turn_congr _ (by rw [e2] at c2; exact c2) _
  · simp only [Ant2.v2, step2, step_d, f2]; exact turn_congr _ c2 _
  · intro c hc
    simp only [Ant2.v2, hb, step_blk, mem_flip]
    have hc1 : c ≠ X.p1 := by intro h; rw [h, e1] at hc; exact hdis _ hp1 hc
    rw [a2 c hc, e2]; simp [hc1]
  · rw [hb, card_flip, card_flip]
    have : X.p2 ∈ flip X.p1 X.blk ↔ X.p2 ∈ X.blk := by
      rw [mem_flip]; simp [Ne.symm hne]
    rw [if_congr this rfl rfl, if_congr c1 rfl rfl, if_congr c2 rfl rfl]
    try ring

theorem run2_equiv (tw : ℕ) {R1 R2 : ℤ × ℤ → Prop} (hdis : ∀ c, R1 c → R2 c → False)
    {X : Ant2} {Z1 Z2 : Ant} (h1 : Equiv R1 X.v1 Z1) (h2 : Equiv R2 X.v2 Z2) :
    ∀ m, (∀ i < m, R1 (run tw Z1 i).p) → (∀ i < m, R2 (run tw Z2 i).p) →
      Equiv R1 (run2 tw X m).v1 (run tw Z1 m) ∧ Equiv R2 (run2 tw X m).v2 (run tw Z2 m) ∧
        ((run2 tw X m).blk.card : ℤ) - X.blk.card =
          ((run tw Z1 m).blk.card - Z1.blk.card) + ((run tw Z2 m).blk.card - Z2.blk.card) := by
  intro m
  induction m with
  | zero => intro _ _; exact ⟨h1, h2, by simp [run, run2]⟩
  | succ m ih =>
    intro t1 t2
    obtain ⟨g1, g2, gc⟩ := ih (fun i hi => t1 i (by omega)) (fun i hi => t2 i (by omega))
    obtain ⟨k1, k2, kc⟩ := step2_equiv tw hdis g1 g2 (t1 m (by omega)) (t2 m (by omega))
    refine ⟨k1, k2, ?_⟩
    rw [run2_succ, run_succ, run_succ, kc, card_step, card_step]
    linarith

section Highway2

variable {tw : ℕ} {A1 A2 : ℤ × ℤ → Prop} {H1 H2 : Ant} {P : ℕ} {v1 v2 : ℤ × ℤ}

/-- **Highway lemma for two ants.** -/
theorem highway2 (hd1 : HighwayData tw A1 H1 P v1) (hd2 : HighwayData tw A2 H2 P v2)
    (X : ℕ → Ant2) (hX : ∀ n, X (n + 1) = step2 tw (X n)) (T : ℕ) (q1 q2 : ℤ × ℤ)
    (hdis : ∀ k : ℕ, ∀ c, reg A1 (q1 + (k : ℤ) • v1) c → reg A2 (q2 + (k : ℤ) • v2) c → False)
    (h01 : Equiv (reg A1 q1) (X T).v1 (shift q1 H1))
    (h02 : Equiv (reg A2 q2) (X T).v2 (shift q2 H2)) (hP : 0 < P) :
    ∀ n, T ≤ n → ((X (n + P)).blk.card : ℤ) = (X n).blk.card +
      ((run tw H1 P).blk.card - H1.blk.card) + ((run tw H2 P).blk.card - H2.blk.card) := by
  have hrun : ∀ n m, X (n + m) = run2 tw (X n) m := by
    intro n m
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, hX, ih, run2_succ]
  have hper : ∀ k : ℕ, Equiv (reg A1 (q1 + (k : ℤ) • v1)) (X (T + P * k)).v1
      (shift (q1 + (k : ℤ) • v1) H1) ∧ Equiv (reg A2 (q2 + (k : ℤ) • v2)) (X (T + P * k)).v2
      (shift (q2 + (k : ℤ) • v2) H2) := by
    intro k
    induction k with
    | zero => simpa using ⟨h01, h02⟩
    | succ k ih =>
      obtain ⟨g1, g2, -⟩ := run2_equiv tw (hdis k) ih.1 ih.2 P (shift_traj hd1 _)
        (shift_traj hd2 _)
      have p1 := period hd1 (Equiv.refl (reg A1 (q1 + (k : ℤ) • v1)) (shift _ H1))
      have p2 := period hd2 (Equiv.refl (reg A2 (q2 + (k : ℤ) • v2)) (shift _ H2))
      have sub : ∀ (A : ℤ × ℤ → Prop) (q v : ℤ × ℤ), (∀ c, A c → A (c + v)) →
          ∀ c, reg A (q + v) c → reg A q c := by
        intro A q v hf c hc
        have := hf _ hc
        have e : c - (q + v) + v = c - q := by abel
        simp only [reg]; rwa [e] at this
      have e1 : q1 + (((k + 1 : ℕ) : ℤ)) • v1 = q1 + (k : ℤ) • v1 + v1 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      have e2 : q2 + (((k + 1 : ℕ) : ℤ)) • v2 = q2 + (k : ℤ) • v2 + v2 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      have e3 : T + P * (k + 1) = T + P * k + P := by ring
      rw [e1, e2, e3, hrun]
      exact ⟨(g1.mono' (sub A1 _ _ hd1.forward)).trans' p1,
        (g2.mono' (sub A2 _ _ hd2.forward)).trans' p2⟩
  have inside : ∀ k j, j ≤ P →
      ((X (T + P * k + j)).blk.card : ℤ) - (X (T + P * k)).blk.card =
        ((run tw H1 j).blk.card - H1.blk.card) + ((run tw H2 j).blk.card - H2.blk.card) := by
    intro k j hj
    obtain ⟨-, -, hc⟩ := run2_equiv tw (hdis k) (hper k).1 (hper k).2 j
      (fun i hi => shift_traj hd1 _ i (by omega)) (fun i hi => shift_traj hd2 _ i (by omega))
    rw [run_shift, run_shift, card_shift, card_shift, card_shift, card_shift] at hc
    rw [hrun]; exact hc
  intro n hn
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < P ∧ n = T + P * k + j :=
    ⟨(n - T) / P, (n - T) % P, Nat.mod_lt _ hP, by
      have := Nat.div_add_mod (n - T) P; omega⟩
  have i1 := inside k j hj.le
  have i2 := inside (k + 1) j hj.le
  have i3 := inside k P le_rfl
  have hidx : T + P * k + j + P = T + P * (k + 1) + j := by ring
  have hidx' : T + P * k + P = T + P * (k + 1) := by ring
  rw [hidx]
  rw [hidx'] at i3
  linarith

end Highway2

/-! ## Fast model for two ants -/

/-- The colours: the black cells are the set bits of `M`, all inside the box. -/
def Cells (B : Box) (blk : Finset (ℤ × ℤ)) (M : ℕ) : Prop :=
  ∀ c : ℤ × ℤ, c ∈ blk ↔ ∃ x y, x < B.WD ∧ y < B.HT ∧ c = B.cell x y ∧ M.testBit (B.idx x y)

theorem Cells.flip {B : Box} {blk : Finset (ℤ × ℤ)} {M px py : ℕ} (h : Cells B blk M)
    (hx : px < B.WD) (hy : py < B.HT) :
    Cells B (Langton.flip (B.cell px py) blk) (M ^^^ 2 ^ B.idx px py) := by
  have hr : Rep B ⟨blk, B.cell px py, 0⟩ ⟨px, py, 0, M, blk.card⟩ :=
    ⟨hx, hy, rfl, rfl, by norm_num, rfl, h⟩
  exact hr.flip _ (fun c => mem_flip)

theorem Cells.mem_iff {B : Box} {blk : Finset (ℤ × ℤ)} {M px py : ℕ} (h : Cells B blk M)
    (hx : px < B.WD) (hy : py < B.HT) : B.cell px py ∈ blk ↔ M.testBit (B.idx px py) := by
  have hr : Rep B ⟨blk, B.cell px py, 0⟩ ⟨px, py, 0, M, blk.card⟩ :=
    ⟨hx, hy, rfl, rfl, by norm_num, rfl, h⟩
  exact hr.mem_iff

/-- Move one cell in direction `d` inside the box. -/
def mv (B : Box) (d px py : ℕ) : Option (ℕ × ℕ) :=
  if d = 0 then (if px + 1 < B.WD then some (px + 1, py) else none)
  else if d = 1 then (if py + 1 < B.HT then some (px, py + 1) else none)
  else if d = 2 then (if 0 < px then some (px - 1, py) else none)
  else (if 0 < py then some (px, py - 1) else none)

theorem mv_spec {B : Box} {d px py x y : ℕ} (hd : d < 4) (hx : px < B.WD) (hy : py < B.HT)
    (h : mv B d px py = some (x, y)) :
    x < B.WD ∧ y < B.HT ∧ B.cell x y = B.cell px py + dirVec d := by
  unfold mv at h
  split_ifs at h with h0 h0' h1 h1' h2 h2' h3 <;> try (simp at h; done)
  all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h)
  · refine ⟨h0', hy, ?_⟩; rw [h0]; simp [Box.cell, dirVec]; ring
  · refine ⟨hx, h1', ?_⟩; rw [h1]; simp [Box.cell, dirVec]; ring
  · refine ⟨by omega, hy, ?_⟩; rw [h2]; simp [Box.cell, dirVec]
    push_cast [Nat.cast_sub (by omega : 1 ≤ px)]; ring
  · have h3' : d = 3 := by omega
    refine ⟨hx, by omega, ?_⟩; rw [h3']; simp [Box.cell, dirVec]
    push_cast [Nat.cast_sub (by omega : 1 ≤ py)]; ring

/-- Fast two-ant state. -/
structure FS2 where
  x1 : ℕ
  y1 : ℕ
  d1 : ℕ
  x2 : ℕ
  y2 : ℕ
  d2 : ℕ
  M : ℕ
  c : ℕ

/-- New count after flipping a cell of colour `b`. -/
def cnt (b : Bool) (c : ℕ) : ℕ := if b then c - 1 else c + 1

/-- One fast iteration. -/
def fstep2 (B : Box) (tw : ℕ) (e : FS2) : Option FS2 :=
  let i1 := B.idx e.x1 e.y1
  let i2 := B.idx e.x2 e.y2
  let b1 := e.M.testBit i1
  let b2 := e.M.testBit i2
  let n1 := turn tw (b1 = true) e.d1
  let n2 := turn tw (b2 = true) e.d2
  let M := if i1 = i2 then e.M ^^^ 2 ^ i1 else (e.M ^^^ 2 ^ i1) ^^^ 2 ^ i2
  let c := if i1 = i2 then cnt b1 e.c else cnt b2 (cnt b1 e.c)
  match mv B n1 e.x1 e.y1, mv B n2 e.x2 e.y2 with
  | some (a, b), some (a', b') => some ⟨a, b, n1, a', b', n2, M, c⟩
  | _, _ => none

def goT (B : Box) (tw : ℕ) : ℕ → FS2 → Option FS2
  | 0, e => some e
  | n + 1, e =>
    match fstep2 B tw e with
    | none => none
    | some e' => goT B tw n e'

def Rep2 (B : Box) (X : Ant2) (e : FS2) : Prop :=
  e.x1 < B.WD ∧ e.y1 < B.HT ∧ e.x2 < B.WD ∧ e.y2 < B.HT ∧ X.p1 = B.cell e.x1 e.y1 ∧
    X.p2 = B.cell e.x2 e.y2 ∧ X.d1 = e.d1 ∧ e.d1 < 4 ∧ X.d2 = e.d2 ∧ e.d2 < 4 ∧
    e.c = X.blk.card ∧ Cells B X.blk e.M

theorem turn_lt (tw : ℕ) (b : Prop) [Decidable b] (d : ℕ) : turn tw b d < 4 := by
  unfold turn; split_ifs <;> exact Nat.mod_lt _ (by norm_num)

theorem cnt_spec {b : Bool} {c : ℕ} {s : Finset (ℤ × ℤ)} {a : ℤ × ℤ} (hc : c = s.card)
    (hb : a ∈ s ↔ b = true) : cnt b c = (flip a s).card := by
  have hf := card_flip a s
  subst hc
  unfold cnt
  by_cases h : b = true
  · have ha : a ∈ s := hb.mpr h
    have : 0 < s.card := Finset.card_pos.mpr ⟨_, ha⟩
    rw [if_pos ha] at hf
    rw [if_pos h]; omega
  · have ha : a ∉ s := fun h' => h (hb.mp h')
    rw [if_neg ha] at hf
    rw [if_neg h]; omega

theorem fstep2_rep {B : Box} {tw : ℕ} {X : Ant2} {e e' : FS2} (h : Rep2 B X e)
    (hs : fstep2 B tw e = some e') : Rep2 B (step2 tw X) e' := by
  obtain ⟨hx1, hy1, hx2, hy2, hp1, hp2, hd1, hd14, hd2, hd24, hc, hm⟩ := h
  have c1 : X.p1 ∈ X.blk ↔ e.M.testBit (B.idx e.x1 e.y1) = true := by
    rw [hp1]; exact hm.mem_iff hx1 hy1
  have c2 : X.p2 ∈ X.blk ↔ e.M.testBit (B.idx e.x2 e.y2) = true := by
    rw [hp2]; exact hm.mem_iff hx2 hy2
  have t1 : turn tw (X.p1 ∈ X.blk) X.d1 = turn tw (e.M.testBit (B.idx e.x1 e.y1) = true) e.d1 := by
    rw [hd1]; exact turn_congr _ c1 _
  have t2 : turn tw (X.p2 ∈ X.blk) X.d2 = turn tw (e.M.testBit (B.idx e.x2 e.y2) = true) e.d2 := by
    rw [hd2]; exact turn_congr _ c2 _
  unfold fstep2 at hs
  simp only at hs
  rcases hm1 : mv B (turn tw (e.M.testBit (B.idx e.x1 e.y1) = true) e.d1) e.x1 e.y1 with _ | ⟨a, b⟩
  · rw [hm1] at hs; simp at hs
  rcases hm2 : mv B (turn tw (e.M.testBit (B.idx e.x2 e.y2) = true) e.d2) e.x2 e.y2 with _ | ⟨a', b'⟩
  · rw [hm1, hm2] at hs; simp at hs
  rw [hm1, hm2] at hs
  simp only [Option.some.injEq] at hs
  subst hs
  obtain ⟨ha, hb, hcell⟩ := mv_spec (turn_lt _ _ _) hx1 hy1 hm1
  obtain ⟨ha', hb', hcell'⟩ := mv_spec (turn_lt _ _ _) hx2 hy2 hm2
  have hpeq : X.p1 = X.p2 ↔ B.idx e.x1 e.y1 = B.idx e.x2 e.y2 := by
    rw [hp1, hp2]
    constructor
    · intro h; obtain ⟨h1, h2⟩ := B.cell_inj h; rw [h1, h2]
    · intro h; obtain ⟨h1, h2⟩ := B.idx_inj hx1 hx2 h; rw [h1, h2]
  refine ⟨ha, hb, ha', hb', ?_, ?_, ?_, turn_lt _ _ _, ?_, turn_lt _ _ _, ?_, ?_⟩
  · simp only [step2]; rw [hcell, ← hp1, t1]
  · simp only [step2]; rw [hcell', ← hp2, t2]
  · simp only [step2]; exact t1
  · simp only [step2]; exact t2
  · simp only [step2]
    by_cases he : B.idx e.x1 e.y1 = B.idx e.x2 e.y2
    · simp only [he, ↓reduceIte, hpeq.mpr he]
      exact cnt_spec hc c2
    · have hne : ¬ X.p1 = X.p2 := fun h => he (hpeq.mp h)
      simp only [he, ↓reduceIte, hne]
      refine cnt_spec (cnt_spec hc c1) ?_
      rw [mem_flip, ← c2]
      exact ⟨fun h' => h'.mpr (Ne.symm hne), fun h' => ⟨fun _ => Ne.symm hne, fun _ => h'⟩⟩
  · simp only [step2]
    by_cases he : B.idx e.x1 e.y1 = B.idx e.x2 e.y2
    · simp only [he, ↓reduceIte, hpeq.mpr he]
      rw [hp2]
      exact hm.flip hx2 hy2
    · have hne : ¬ X.p1 = X.p2 := fun h => he (hpeq.mp h)
      simp only [he, ↓reduceIte, hne]
      rw [hp1, hp2]
      exact (hm.flip hx1 hy1).flip hx2 hy2

theorem goT_rep {B : Box} {tw : ℕ} : ∀ n {X : Ant2} {e e' : FS2}, Rep2 B X e →
    goT B tw n e = some e' → Rep2 B (run2 tw X n) e' := by
  intro n
  induction n with
  | zero => intro X e e' h hg; simp only [goT, Option.some.injEq] at hg; subst hg; exact h
  | succ n ih =>
    intro X e e' h hg
    simp only [goT] at hg
    rcases hs : fstep2 B tw e with _ | e1
    · rw [hs] at hg; exact absurd hg (by simp)
    · rw [hs] at hg
      rw [run2_succ']
      exact ih (fstep2_rep h hs) hg

/-- Two fast runs in lockstep, checking `ok` at every time `0, …, n`. -/
def goT2 (B : Box) (tw : ℕ) (ok : FS2 → FS2 → Bool) : ℕ → FS2 → FS2 → Bool
  | 0, e1, e2 => ok e1 e2
  | n + 1, e1, e2 => ok e1 e2 &&
    match fstep2 B tw e1, fstep2 B tw e2 with
    | some a, some b => goT2 B tw ok n a b
    | _, _ => false

theorem goT2_spec {B : Box} {tw : ℕ} {ok : FS2 → FS2 → Bool} : ∀ n {X1 X2 : Ant2} {e1 e2 : FS2},
    goT2 B tw ok n e1 e2 = true → Rep2 B X1 e1 → Rep2 B X2 e2 →
    ∀ j ≤ n, ∃ a b, Rep2 B (run2 tw X1 j) a ∧ Rep2 B (run2 tw X2 j) b ∧ ok a b = true := by
  intro n
  induction n with
  | zero =>
    intro X1 X2 e1 e2 hg h1 h2 j hj
    obtain rfl : j = 0 := by omega
    exact ⟨e1, e2, h1, h2, hg⟩
  | succ n ih =>
    intro X1 X2 e1 e2 hg h1 h2 j hj
    simp only [goT2, Bool.and_eq_true] at hg
    obtain ⟨hok, hg⟩ := hg
    rcases j with _ | j
    · exact ⟨e1, e2, h1, h2, hok⟩
    rcases hs1 : fstep2 B tw e1 with _ | a
    · rw [hs1] at hg; exact absurd hg (by simp)
    rcases hs2 : fstep2 B tw e2 with _ | b
    · rw [hs1, hs2] at hg; exact absurd hg (by simp)
    rw [hs1, hs2] at hg
    rw [run2_succ', run2_succ']
    exact ih hg (fstep2_rep h1 hs1) (fstep2_rep h2 hs2) j (by omega)

/-- The views of the ants as one-ant fast states. -/
def FS2.f1 (e : FS2) : FS := ⟨e.x1, e.y1, e.d1, e.M, e.c⟩
def FS2.f2 (e : FS2) : FS := ⟨e.x2, e.y2, e.d2, e.M, e.c⟩

theorem Rep2.v1 {B : Box} {X : Ant2} {e : FS2} (h : Rep2 B X e) : Rep B X.v1 e.f1 :=
  ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2⟩

theorem Rep2.v2 {B : Box} {X : Ant2} {e : FS2} (h : Rep2 B X e) : Rep B X.v2 e.f2 :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

end Langton
