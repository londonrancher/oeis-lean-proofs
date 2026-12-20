import OeisProofs.Langton.Basic

/-!
# An efficient executable model of one ant (for kernel evaluation)

The black cells inside a box `[-OX, WD - OX) × [-OY, HT - OY)` are the set bits of one natural
number `M` (cell `(x - OX, y - OY)` is bit `x + WD * y`). The kernel evaluates `testBit`, `^^^`
and `2 ^ i` with its GMP-accelerated `Nat` operations. `go_rep` proves that a run of the fast
model that stays in the box tracks the faithful model `run`.
-/

namespace Langton

/-- The box. -/
structure Box where
  WD : ℕ
  HT : ℕ
  OX : ℕ
  OY : ℕ

/-- Bit index of box coordinates `(x, y)`. -/
def Box.idx (B : Box) (x y : ℕ) : ℕ := x + B.WD * y

/-- The cell of box coordinates `(x, y)`. -/
def Box.cell (B : Box) (x y : ℕ) : ℤ × ℤ := ((x : ℤ) - B.OX, (y : ℤ) - B.OY)

theorem Box.idx_inj (B : Box) {x y x' y' : ℕ} (hx : x < B.WD) (hx' : x' < B.WD)
    (h : B.idx x y = B.idx x' y') : x = x' ∧ y = y' := by
  unfold Box.idx at h
  have h1 : (x + B.WD * y) % B.WD = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have h2 : (x' + B.WD * y') % B.WD = x' := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
  have hxx : x = x' := by rw [← h1, ← h2, h]
  subst hxx
  refine ⟨rfl, ?_⟩
  have hW : 0 < B.WD := by omega
  have := Nat.eq_of_mul_eq_mul_left hW (by omega : B.WD * y = B.WD * y')
  exact this

theorem Box.cell_inj (B : Box) {x y x' y' : ℕ} (h : B.cell x y = B.cell x' y') :
    x = x' ∧ y = y' := by
  simp only [Box.cell, Prod.mk.injEq] at h
  omega

/-- Fast state: box coordinates of the ant, direction, packed colours, number of black cells. -/
structure FS where
  px : ℕ
  py : ℕ
  d : ℕ
  M : ℕ
  c : ℕ

/-- One move of the fast model; `none` if the ant would leave the box. -/
def fstep (B : Box) (tw : ℕ) (e : FS) : Option FS :=
  let i := B.idx e.px e.py
  let b := e.M.testBit i
  let d := if b then (e.d + (4 - tw)) % 4 else (e.d + tw) % 4
  let M := e.M ^^^ 2 ^ i
  let c := if b then e.c - 1 else e.c + 1
  if d = 0 then (if e.px + 1 < B.WD then some ⟨e.px + 1, e.py, d, M, c⟩ else none)
  else if d = 1 then (if e.py + 1 < B.HT then some ⟨e.px, e.py + 1, d, M, c⟩ else none)
  else if d = 2 then (if 0 < e.px then some ⟨e.px - 1, e.py, d, M, c⟩ else none)
  else (if 0 < e.py then some ⟨e.px, e.py - 1, d, M, c⟩ else none)

/-- `n` moves of the fast model. -/
def go (B : Box) (tw : ℕ) : ℕ → FS → Option FS
  | 0, e => some e
  | n + 1, e =>
    match fstep B tw e with
    | none => none
    | some e' => go B tw n e'

/-- The fast state `e` represents the faithful state `s`. -/
def Rep (B : Box) (s : Ant) (e : FS) : Prop :=
  e.px < B.WD ∧ e.py < B.HT ∧ s.p = B.cell e.px e.py ∧ s.d = e.d ∧ e.d < 4 ∧
    e.c = s.blk.card ∧
    ∀ c : ℤ × ℤ, c ∈ s.blk ↔ ∃ x y, x < B.WD ∧ y < B.HT ∧ c = B.cell x y ∧ e.M.testBit (B.idx x y)

theorem run_succ' (tw : ℕ) (s : Ant) (n : ℕ) : run tw s (n + 1) = run tw (step tw s) n := by
  rw [Nat.add_comm, run_add]; rfl

theorem dirVec_mod (d : ℕ) : dirVec (d % 4) = dirVec d := by
  unfold dirVec; rw [Nat.mod_mod]

/-- The colour of the ant's cell is the bit at its index. -/
theorem Rep.mem_iff {B : Box} {s : Ant} {e : FS} (h : Rep B s e) :
    s.p ∈ s.blk ↔ e.M.testBit (B.idx e.px e.py) := by
  obtain ⟨hx, hy, hp, -, -, -, hm⟩ := h
  rw [hm, hp]
  constructor
  · rintro ⟨x, y, hx', hy', hc, hb⟩
    obtain ⟨rfl, rfl⟩ := B.cell_inj hc
    exact hb
  · intro hb; exact ⟨_, _, hx, hy, rfl, hb⟩

/-- The colours after flipping the ant's cell. -/
theorem Rep.flip {B : Box} {s : Ant} {e : FS} (h : Rep B s e) (blk' : Finset (ℤ × ℤ))
    (hblk : ∀ c, c ∈ blk' ↔ (c ∈ s.blk ↔ c ≠ s.p)) :
    ∀ c : ℤ × ℤ, c ∈ blk' ↔ ∃ x y, x < B.WD ∧ y < B.HT ∧ c = B.cell x y ∧
      (e.M ^^^ 2 ^ B.idx e.px e.py).testBit (B.idx x y) := by
  obtain ⟨hx, hy, hp, -, -, -, hm⟩ := h
  intro c
  rw [hblk, hm, hp]
  constructor
  · intro hc
    by_cases hcp : c = B.cell e.px e.py
    · subst hcp
      refine ⟨_, _, hx, hy, rfl, ?_⟩
      have : ¬ ∃ x y, x < B.WD ∧ y < B.HT ∧ B.cell e.px e.py = B.cell x y ∧
          e.M.testBit (B.idx x y) := fun h' => (hc.mp h') rfl
      simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true, Bool.xor_true,
        Bool.not_eq_eq_eq_not, Bool.not_true]
      by_contra hb
      exact this ⟨_, _, hx, hy, rfl, by simpa using hb⟩
    · obtain ⟨x, y, hx', hy', rfl, hb⟩ := hc.mpr hcp
      refine ⟨x, y, hx', hy', rfl, ?_⟩
      have hne : B.idx e.px e.py ≠ B.idx x y := by
        intro hi; obtain ⟨rfl, rfl⟩ := B.idx_inj hx hx' hi; exact hcp rfl
      simp [Nat.testBit_xor, Nat.testBit_two_pow, hne, hb]
  · rintro ⟨x, y, hx', hy', rfl, hb⟩
    by_cases hxy : x = e.px ∧ y = e.py
    · obtain ⟨rfl, rfl⟩ := hxy
      simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true, Bool.xor_true,
        Bool.not_eq_eq_eq_not, Bool.not_true] at hb
      constructor
      · rintro ⟨x, y, hx'', hy'', hc, hb'⟩
        obtain ⟨rfl, rfl⟩ := B.cell_inj hc
        simp [hb] at hb'
      · intro h'; exact absurd rfl h'
    · have hne : B.idx e.px e.py ≠ B.idx x y := by
        intro hi; obtain ⟨h1, h2⟩ := B.idx_inj hx hx' hi; exact hxy ⟨h1.symm, h2.symm⟩
      have hcne : B.cell x y ≠ B.cell e.px e.py := by
        intro hc; obtain ⟨h1, h2⟩ := B.cell_inj hc; exact hxy ⟨h1, h2⟩
      simp only [Nat.testBit_xor, Nat.testBit_two_pow, hne, decide_false, Bool.xor_false] at hb
      exact ⟨fun _ => hcne, fun _ => ⟨x, y, hx', hy', rfl, hb⟩⟩

theorem fstep_rep {B : Box} {tw : ℕ} {s : Ant} {e e' : FS} (h : Rep B s e)
    (hs : fstep B tw e = some e') : Rep B (step tw s) e' := by
  have hcol := h.mem_iff
  have hfl := h.flip
  obtain ⟨hx, hy, hp, hd, hd4, hc, hm⟩ := h
  -- the new colours
  have hblk : ∀ c : ℤ × ℤ, c ∈ (step tw s).blk ↔ ∃ x y, x < B.WD ∧ y < B.HT ∧ c = B.cell x y ∧
      (e.M ^^^ 2 ^ B.idx e.px e.py).testBit (B.idx x y) := by
    apply hfl
    intro c
    unfold step
    split_ifs with hin
    · simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hne, hc'⟩; exact ⟨fun _ => hne, fun _ => hc'⟩
      · intro h'
        by_cases hcp : c = s.p
        · subst hcp; exact absurd (h'.mp hin) (fun h'' => h'' rfl)
        · exact ⟨hcp, h'.mpr hcp⟩
    · simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hc')
        · exact ⟨fun h'' => absurd h'' hin, fun h'' => absurd rfl h''⟩
        · exact ⟨fun _ h'' => hin (h'' ▸ hc'), fun _ => hc'⟩
      · intro h'
        by_cases hcp : c = s.p
        · exact Or.inl hcp
        · exact Or.inr (h'.mpr hcp)
  have hcard : ((step tw s).blk.card : ℤ) = s.blk.card + if s.p ∈ s.blk then -1 else 1 :=
    card_step tw s
  -- the new direction and position
  have hstep_d : (step tw s).d = if s.p ∈ s.blk then (s.d + (4 - tw)) % 4 else (s.d + tw) % 4 := by
    unfold step; split_ifs <;> rfl
  have hstep_p : (step tw s).p = s.p + dirVec (step tw s).d := by
    rw [hstep_d]; unfold step; split_ifs <;> rfl
  unfold fstep at hs
  simp only at hs
  set b := e.M.testBit (B.idx e.px e.py) with hb
  set dn := (if b = true then (e.d + (4 - tw)) % 4 else (e.d + tw) % 4) with hdn
  have hdn' : (step tw s).d = dn := by
    rw [hstep_d, hdn, hd]; simp only [hcol, ← hb]
  have hdn4 : dn < 4 := by rw [hdn]; split_ifs <;> exact Nat.mod_lt _ (by norm_num)
  have hcn : ((if b = true then e.c - 1 else e.c + 1 : ℕ) : ℤ) = (step tw s).blk.card := by
    rw [hcard, ← hc]
    by_cases hbb : b = true
    · have hin : s.p ∈ s.blk := hcol.mpr hbb
      have : 0 < e.c := by rw [hc]; exact Finset.card_pos.mpr ⟨_, hin⟩
      simp only [hbb, hin, ↓reduceIte]; push_cast [Nat.cast_sub (by omega : 1 ≤ e.c)]; ring
    · have hin : s.p ∉ s.blk := fun h' => hbb (hcol.mp h')
      simp only [hbb, hin, ↓reduceIte, Bool.false_eq_true]; push_cast; ring
  have common : ∀ px py : ℕ, px < B.WD → py < B.HT → B.cell px py = s.p + dirVec dn →
      Rep B (step tw s) ⟨px, py, dn, e.M ^^^ 2 ^ B.idx e.px e.py,
        if b = true then e.c - 1 else e.c + 1⟩ := by
    intro px py hpx hpy hcell
    exact ⟨hpx, hpy, by rw [hstep_p, hdn', hcell], hdn', hdn4, by exact_mod_cast hcn, hblk⟩
  generalize (if b = true then e.c - 1 else e.c + 1) = cv at hs common
  split_ifs at hs with h0 h0' h1 h1' h2 h2' h3 <;> try (simp at hs; done)
  all_goals (obtain rfl := Option.some.inj hs)
  · apply common _ _ h0' hy
    rw [hp, h0]; simp [Box.cell, dirVec]; ring
  · apply common _ _ hx h1'
    rw [hp, h1]; simp [Box.cell, dirVec]; ring
  · apply common _ _ (by omega) hy
    rw [hp, h2]; simp [Box.cell, dirVec]; push_cast [Nat.cast_sub (by omega : 1 ≤ e.px)]; ring
  · have h3' : dn = 3 := by omega
    apply common _ _ hx (by omega)
    rw [hp, h3']; simp [Box.cell, dirVec]; push_cast [Nat.cast_sub (by omega : 1 ≤ e.py)]; ring

theorem go_rep {B : Box} {tw : ℕ} : ∀ n {s : Ant} {e e' : FS}, Rep B s e →
    go B tw n e = some e' → Rep B (run tw s n) e' := by
  intro n
  induction n with
  | zero => intro s e e' h hg; simp only [go, Option.some.injEq] at hg; subst hg; exact h
  | succ n ih =>
    intro s e e' h hg
    simp only [go] at hg
    rcases hs : fstep B tw e with _ | e1
    · rw [hs] at hg; exact absurd hg (by simp)
    · rw [hs] at hg
      rw [run_succ']
      exact ih (fstep_rep h hs) hg

/-- Two fast runs in lockstep, checking `ok` at every time `0, …, n`. -/
def go2 (B : Box) (tw : ℕ) (ok : FS → FS → Bool) : ℕ → FS → FS → Bool
  | 0, e1, e2 => ok e1 e2
  | n + 1, e1, e2 => ok e1 e2 &&
    match fstep B tw e1, fstep B tw e2 with
    | some a, some b => go2 B tw ok n a b
    | _, _ => false

theorem go2_spec {B : Box} {tw : ℕ} {ok : FS → FS → Bool} : ∀ n {s1 s2 : Ant} {e1 e2 : FS},
    go2 B tw ok n e1 e2 = true → Rep B s1 e1 → Rep B s2 e2 →
    ∀ j ≤ n, ∃ a b, Rep B (run tw s1 j) a ∧ Rep B (run tw s2 j) b ∧ ok a b = true := by
  intro n
  induction n with
  | zero =>
    intro s1 s2 e1 e2 hg h1 h2 j hj
    obtain rfl : j = 0 := by omega
    exact ⟨e1, e2, h1, h2, hg⟩
  | succ n ih =>
    intro s1 s2 e1 e2 hg h1 h2 j hj
    simp only [go2, Bool.and_eq_true] at hg
    obtain ⟨hok, hg⟩ := hg
    rcases j with _ | j
    · exact ⟨e1, e2, h1, h2, hok⟩
    rcases hs1 : fstep B tw e1 with _ | a
    · rw [hs1] at hg; exact absurd hg (by simp)
    rcases hs2 : fstep B tw e2 with _ | b
    · rw [hs1, hs2] at hg; exact absurd hg (by simp)
    rw [hs1, hs2] at hg
    rw [run_succ', run_succ']
    exact ih hg (fstep_rep h1 hs1) (fstep_rep h2 hs2) j (by omega)

/-- The empty grid. -/
theorem rep_init (B : Box) (d : ℕ) (hd : d < 4) (hx : B.OX < B.WD) (hy : B.OY < B.HT) :
    Rep B ⟨∅, 0, d⟩ ⟨B.OX, B.OY, d, 0, 0⟩ :=
  ⟨hx, hy, by simp [Box.cell]; rfl, rfl, hd, rfl, by simp⟩

/-! ## Reading off the colours on a region -/

/-- Check that, on the cells of the sub-box `[x0, x1) × [y0, y1)` (box coordinates) lying in the
region `A` translated to the ant, the black cells are exactly the cells of `pat` (relative to
the ant), and that `pat` lies in the sub-box. -/
def checkReg (B : Box) (e : FS) (A : ℤ × ℤ → Bool) (pat : List (ℤ × ℤ))
    (x0 x1 y0 y1 : ℕ) : Bool :=
  let q := B.cell e.px e.py
  ((List.range' x0 (x1 - x0)).all fun x => (List.range' y0 (y1 - y0)).all fun y =>
    !(A (B.cell x y - q)) || (e.M.testBit (B.idx x y) == decide (B.cell x y - q ∈ pat))) &&
  pat.all fun r => decide (x0 ≤ (r + q).1 + B.OX ∧ (r + q).1 + B.OX < x1 ∧
    y0 ≤ (r + q).2 + B.OY ∧ (r + q).2 + B.OY < y1)

theorem agree_of_checkReg (dd : ℕ) {B : Box} {s : Ant} {e : FS} (h : Rep B s e) {A : ℤ × ℤ → Bool}
    {pat : List (ℤ × ℤ)} {x0 x1 y0 y1 : ℕ} (hc : checkReg B e A pat x0 x1 y0 y1 = true)
    (hx1 : x1 ≤ B.WD) (hy1 : y1 ≤ B.HT)
    (hcov : ∀ c : ℤ × ℤ, A (c - B.cell e.px e.py) = true → 0 ≤ c.1 + B.OX → c.1 + B.OX < B.WD →
      0 ≤ c.2 + B.OY → c.2 + B.OY < B.HT →
      x0 ≤ c.1 + B.OX ∧ c.1 + B.OX < x1 ∧ y0 ≤ c.2 + B.OY ∧ c.2 + B.OY < y1) :
    Agree (reg (fun c => A c = true) s.p) s.blk (shift s.p ⟨pat.toFinset, 0, dd⟩).blk := by
  obtain ⟨hx, hy, hp, -, -, -, hm⟩ := h
  unfold checkReg at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨hcells, hpat⟩ := hc
  intro c hcA
  simp only [reg] at hcA
  rw [mem_shift_blk, List.mem_toFinset, hm, hp]
  rw [hp] at hcA
  by_cases hin : 0 ≤ c.1 + B.OX ∧ c.1 + B.OX < B.WD ∧ 0 ≤ c.2 + B.OY ∧ c.2 + B.OY < B.HT
  · obtain ⟨h1, h2, h3, h4⟩ := hin
    obtain ⟨g1, g2, g3, g4⟩ := hcov c hcA h1 h2 h3 h4
    set x := (c.1 + B.OX).toNat
    set y := (c.2 + B.OY).toNat
    have hcxy : c = B.cell x y := by
      simp only [Box.cell, x, y]; ext <;> simp <;> omega
    have := hcells x ⟨by omega, by omega⟩ y ⟨by omega, by omega⟩
    rw [← hcxy] at this
    rcases this with hA | hbit
    · rw [hA] at hcA; exact absurd hcA (by simp)
    constructor
    · rintro ⟨x', y', hx', hy', hc', hb'⟩
      rw [hcxy] at hc'
      obtain ⟨rfl, rfl⟩ := B.cell_inj hc'
      rw [hb'] at hbit; simpa using hbit.symm
    · intro hpm
      exact ⟨x, y, by omega, by omega, hcxy, by rw [hbit]; simpa using hpm⟩
  · constructor
    · rintro ⟨x', y', hx', hy', rfl, -⟩
      exact absurd ⟨by simp [Box.cell], by simp [Box.cell]; omega, by simp [Box.cell],
        by simp [Box.cell]; omega⟩ hin
    · intro hpm
      have := hpat _ hpm
      simp only [sub_add_cancel] at this
      exact absurd ⟨by omega, by omega, by omega, by omega⟩ hin

end Langton
