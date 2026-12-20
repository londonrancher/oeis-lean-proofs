import OeisProofs.Tiling.Basic

/-!
# An efficient executable model of a tiling ant (for kernel evaluation)

The black tiles inside a box of lattice cells `[-OX, WD - OX) × [-OY, HT - OY)` (tile types
`< K`) are the set bits of one natural number `M`: the tile of type `t` in the cell with box
coordinates `(x, y)` is bit `t + K * (x + WD * y)`. The kernel evaluates `testBit`, `^^^` and
`2 ^ i` with its GMP-accelerated `Nat` operations. `go_rep` proves that a run of the fast model
that stays in the box tracks the faithful model `run`.
-/

namespace Tiling

/-- The box. -/
structure Box where
  WD : ℕ
  HT : ℕ
  OX : ℕ
  OY : ℕ
  K : ℕ

/-- Bit index of the tile of type `t` in the cell with box coordinates `(x, y)`. -/
def Box.idx (B : Box) (x y t : ℕ) : ℕ := t + B.K * (x + B.WD * y)

/-- The cell of box coordinates `(x, y)`. -/
def Box.cell (B : Box) (x y : ℕ) : ℤ × ℤ := ((x : ℤ) - B.OX, (y : ℤ) - B.OY)

theorem Box.idx_inj (B : Box) {x y t x' y' t' : ℕ} (hx : x < B.WD) (hx' : x' < B.WD)
    (ht : t < B.K) (ht' : t' < B.K)
    (h : B.idx x y t = B.idx x' y' t') : x = x' ∧ y = y' ∧ t = t' := by
  unfold Box.idx at h
  have h1 : (t + B.K * (x + B.WD * y)) % B.K = t := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have h2 : (t' + B.K * (x' + B.WD * y')) % B.K = t' := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht']
  have htt : t = t' := by rw [← h1, ← h2, h]
  subst htt
  have hK : 0 < B.K := by omega
  have e := Nat.eq_of_mul_eq_mul_left hK (by omega : B.K * (x + B.WD * y) = B.K * (x' + B.WD * y'))
  have g1 : (x + B.WD * y) % B.WD = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have g2 : (x' + B.WD * y') % B.WD = x' := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
  have hxx : x = x' := by rw [← g1, ← g2, e]
  subst hxx
  have hW : 0 < B.WD := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hW (by omega : B.WD * y = B.WD * y'), rfl⟩

theorem Box.cell_inj (B : Box) {x y x' y' : ℕ} (h : B.cell x y = B.cell x' y') :
    x = x' ∧ y = y' := by
  simp only [Box.cell, Prod.mk.injEq] at h
  omega

/-- Fast state: box coordinates of the ant's cell, tile type, heading, packed colours, number
of black tiles. -/
structure FS where
  px : ℕ
  py : ℕ
  t : ℕ
  d : ℕ
  M : ℕ
  c : ℕ
deriving DecidableEq

/-- One move of the fast model; `none` if the ant would leave the box. -/
def fstep (B : Box) (tr : Table) (e : FS) : Option FS :=
  let i := B.idx e.px e.py e.t
  let b := e.M.testBit i
  let r := tr e.t e.d b
  let nx : ℤ := (e.px : ℤ) + r.1.1
  let ny : ℤ := (e.py : ℤ) + r.1.2
  if 0 ≤ nx ∧ nx < B.WD ∧ 0 ≤ ny ∧ ny < B.HT ∧ r.2.1 < B.K then
    some ⟨nx.toNat, ny.toNat, r.2.1, r.2.2, e.M ^^^ 2 ^ i, if b then e.c - 1 else e.c + 1⟩
  else none

/-- `n` moves of the fast model. -/
def go (B : Box) (tr : Table) : ℕ → FS → Option FS
  | 0, e => some e
  | n + 1, e =>
    match fstep B tr e with
    | none => none
    | some e' => go B tr n e'

/-- The fast state `e` represents the faithful state `s`. -/
def Rep (B : Box) (s : Ant) (e : FS) : Prop :=
  e.px < B.WD ∧ e.py < B.HT ∧ s.p = B.cell e.px e.py ∧ s.t = e.t ∧ e.t < B.K ∧ s.d = e.d ∧
    e.c = s.blk.card ∧
    ∀ x : Tile, x ∈ s.blk ↔ ∃ px py, px < B.WD ∧ py < B.HT ∧ x.2 < B.K ∧ x.1 = B.cell px py ∧
      e.M.testBit (B.idx px py x.2)

/-- The colour of the ant's tile is the bit at its index. -/
theorem Rep.mem_iff {B : Box} {s : Ant} {e : FS} (h : Rep B s e) :
    (s.p, s.t) ∈ s.blk ↔ e.M.testBit (B.idx e.px e.py e.t) := by
  obtain ⟨hx, hy, hp, ht, htK, -, -, hm⟩ := h
  rw [hm, hp, ht]
  constructor
  · rintro ⟨x, y, hx', hy', -, hc, hb⟩
    obtain ⟨rfl, rfl⟩ := B.cell_inj hc
    exact hb
  · intro hb; exact ⟨_, _, hx, hy, htK, rfl, hb⟩

/-- The colours after flipping the ant's tile. -/
theorem Rep.flip {B : Box} {s : Ant} {e : FS} (h : Rep B s e) (blk' : Finset Tile)
    (hblk : ∀ x, x ∈ blk' ↔ (x ∈ s.blk ↔ x ≠ (s.p, s.t))) :
    ∀ x : Tile, x ∈ blk' ↔ ∃ px py, px < B.WD ∧ py < B.HT ∧ x.2 < B.K ∧ x.1 = B.cell px py ∧
      (e.M ^^^ 2 ^ B.idx e.px e.py e.t).testBit (B.idx px py x.2) := by
  obtain ⟨hx, hy, hp, ht, htK, -, -, hm⟩ := h
  intro x
  rw [hblk, hm, hp, ht]
  obtain ⟨c, u⟩ := x
  simp only
  constructor
  · intro hc
    by_cases hcp : (c, u) = (B.cell e.px e.py, e.t)
    · simp only [Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      refine ⟨_, _, hx, hy, htK, rfl, ?_⟩
      have : ¬ ∃ x y, x < B.WD ∧ y < B.HT ∧ e.t < B.K ∧ B.cell e.px e.py = B.cell x y ∧
          e.M.testBit (B.idx x y e.t) := fun h' => (hc.mp h') rfl
      simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true, Bool.xor_true,
        Bool.not_eq_eq_eq_not, Bool.not_true]
      by_contra hb
      exact this ⟨_, _, hx, hy, htK, rfl, by simpa using hb⟩
    · obtain ⟨x, y, hx', hy', hu, rfl, hb⟩ := hc.mpr hcp
      refine ⟨x, y, hx', hy', hu, rfl, ?_⟩
      have hne : B.idx e.px e.py e.t ≠ B.idx x y u := by
        intro hi; obtain ⟨rfl, rfl, rfl⟩ := B.idx_inj hx hx' htK hu hi; exact hcp rfl
      simp [Nat.testBit_xor, hne, hb]
  · rintro ⟨x, y, hx', hy', hu, rfl, hb⟩
    by_cases hxy : x = e.px ∧ y = e.py ∧ u = e.t
    · obtain ⟨rfl, rfl, rfl⟩ := hxy
      simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true, Bool.xor_true,
        Bool.not_eq_eq_eq_not, Bool.not_true] at hb
      constructor
      · rintro ⟨x, y, hx'', hy'', -, hc, hb'⟩
        obtain ⟨rfl, rfl⟩ := B.cell_inj hc
        simp [hb] at hb'
      · intro h'; exact absurd rfl h'
    · have hne : B.idx e.px e.py e.t ≠ B.idx x y u := by
        intro hi; obtain ⟨h1, h2, h3⟩ := B.idx_inj hx hx' htK hu hi
        exact hxy ⟨h1.symm, h2.symm, h3.symm⟩
      have hcne : (B.cell x y, u) ≠ (B.cell e.px e.py, e.t) := by
        intro hc; simp only [Prod.mk.injEq] at hc
        obtain ⟨h1, h2⟩ := B.cell_inj hc.1; exact hxy ⟨h1, h2, hc.2⟩
      simp only [Nat.testBit_xor, Nat.testBit_two_pow, hne, decide_false, Bool.xor_false] at hb
      exact ⟨fun _ => hcne, fun _ => ⟨x, y, hx', hy', hu, rfl, hb⟩⟩

theorem fstep_rep {B : Box} {tr : Table} {s : Ant} {e e' : FS} (h : Rep B s e)
    (hs : fstep B tr e = some e') : Rep B (step tr s) e' := by
  have hcol := h.mem_iff
  have hfl := h.flip
  obtain ⟨hx, hy, hp, ht, htK, hd, hc, hm⟩ := h
  have hblk : ∀ x : Tile, x ∈ (step tr s).blk ↔ ∃ px py, px < B.WD ∧ py < B.HT ∧ x.2 < B.K ∧
      x.1 = B.cell px py ∧ (e.M ^^^ 2 ^ B.idx e.px e.py e.t).testBit (B.idx px py x.2) := by
    apply hfl
    intro x
    unfold step
    split_ifs with hin
    · simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hne, hc'⟩; exact ⟨fun _ => hne, fun _ => hc'⟩
      · intro h'
        by_cases hcp : x = (s.p, s.t)
        · subst hcp; exact absurd (h'.mp hin) (fun h'' => h'' rfl)
        · exact ⟨hcp, h'.mpr hcp⟩
    · simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hc')
        · exact ⟨fun h'' => absurd h'' hin, fun h'' => absurd rfl h''⟩
        · exact ⟨fun _ h'' => hin (h'' ▸ hc'), fun _ => hc'⟩
      · intro h'
        by_cases hcp : x = (s.p, s.t)
        · exact Or.inl hcp
        · exact Or.inr (h'.mpr hcp)
  have hcard := card_step tr s
  set b := e.M.testBit (B.idx e.px e.py e.t) with hb
  have hstep : step tr s = ⟨(step tr s).blk, s.p + (tr s.t s.d b).1, (tr s.t s.d b).2.1,
      (tr s.t s.d b).2.2⟩ := by
    unfold step
    by_cases hin : (s.p, s.t) ∈ s.blk
    · have : b = true := hcol.mp hin
      simp only [hin, ↓reduceIte, this]
    · have : b = false := by simpa using (fun h' => hin (hcol.mpr h'))
      simp only [hin, ↓reduceIte, this]
  have hcn : ((if b = true then e.c - 1 else e.c + 1 : ℕ) : ℤ) = (step tr s).blk.card := by
    rw [hcard, ← hc]
    by_cases hbb : b = true
    · have hin : (s.p, s.t) ∈ s.blk := hcol.mpr hbb
      have : 0 < e.c := by rw [hc]; exact Finset.card_pos.mpr ⟨_, hin⟩
      simp only [hbb, hin, ↓reduceIte]; push_cast [Nat.cast_sub (by omega : 1 ≤ e.c)]; ring
    · have hin : (s.p, s.t) ∉ s.blk := fun h' => hbb (hcol.mp h')
      simp only [hbb, hin, ↓reduceIte, Bool.false_eq_true]; push_cast; ring
  unfold fstep at hs
  simp only at hs
  rw [← hb] at hs
  split at hs
  swap
  · exact absurd hs (by simp)
  rename_i hbox
  obtain rfl := Option.some.inj hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := hbox
  rw [ht, hd] at hstep
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_, h5, ?_, by dsimp only; exact_mod_cast hcn, hblk⟩
  · rw [hstep]; simp only [hp, Box.cell]
    ext <;> simp <;> omega
  · rw [hstep]
  · rw [hstep]

theorem go_rep {B : Box} {tr : Table} : ∀ n {s : Ant} {e e' : FS}, Rep B s e →
    go B tr n e = some e' → Rep B (run tr s n) e' := by
  intro n
  induction n with
  | zero => intro s e e' h hg; simp only [go, Option.some.injEq] at hg; subst hg; exact h
  | succ n ih =>
    intro s e e' h hg
    simp only [go] at hg
    rcases hs : fstep B tr e with _ | e1
    · rw [hs] at hg; exact absurd hg (by simp)
    · rw [hs] at hg
      rw [run_succ']
      exact ih (fstep_rep h hs) hg

/-- Two fast runs in lockstep, checking `ok` at every time `0, …, n`. -/
def go2 (B : Box) (tr : Table) (ok : FS → FS → Bool) : ℕ → FS → FS → Bool
  | 0, e1, e2 => ok e1 e2
  | n + 1, e1, e2 => ok e1 e2 &&
    match fstep B tr e1, fstep B tr e2 with
    | some a, some b => go2 B tr ok n a b
    | _, _ => false

theorem go2_spec {B : Box} {tr : Table} {ok : FS → FS → Bool} : ∀ n {s1 s2 : Ant} {e1 e2 : FS},
    go2 B tr ok n e1 e2 = true → Rep B s1 e1 → Rep B s2 e2 →
    ∀ j ≤ n, ∃ a b, Rep B (run tr s1 j) a ∧ Rep B (run tr s2 j) b ∧ ok a b = true := by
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
    rcases hs1 : fstep B tr e1 with _ | a
    · rw [hs1] at hg; exact absurd hg (by simp)
    rcases hs2 : fstep B tr e2 with _ | b
    · rw [hs1, hs2] at hg; exact absurd hg (by simp)
    rw [hs1, hs2] at hg
    rw [run_succ', run_succ']
    exact ih hg (fstep_rep h1 hs1) (fstep_rep h2 hs2) j (by omega)

/-- The empty tiling. -/
theorem rep_init (B : Box) (t d : ℕ) (ht : t < B.K) (hx : B.OX < B.WD) (hy : B.OY < B.HT) :
    Rep B ⟨∅, 0, t, d⟩ ⟨B.OX, B.OY, t, d, 0, 0⟩ :=
  ⟨hx, hy, by simp [Box.cell]; rfl, rfl, ht, rfl, rfl, by simp⟩

/-! ## Reading off the colours on a region -/

/-- The bit index of the tile `r` (relative to the cell `q`). -/
def Box.ridx (B : Box) (q : ℤ × ℤ) (r : Tile) : ℕ :=
  B.idx ((r.1 + q).1 + B.OX).toNat ((r.1 + q).2 + B.OY).toNat r.2

/-- The packed colours of a list of tiles (relative to the cell `q`). -/
def patNat (B : Box) (q : ℤ × ℤ) (pat : List Tile) : ℕ :=
  pat.foldl (fun m r => m ||| 2 ^ B.ridx q r) 0

theorem testBit_foldl (g : Tile → ℕ) (i : ℕ) :
    ∀ (l : List Tile) (m : ℕ), (l.foldl (fun m r => m ||| 2 ^ g r) m).testBit i =
      (m.testBit i || l.any (fun r => g r == i)) := by
  intro l
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow, List.any_cons,
      Bool.or_assoc]
    congr 2

/-- Whether all tiles of `pat` (relative to `q`) lie in the sub-box. -/
def patIn (B : Box) (q : ℤ × ℤ) (pat : List Tile) (x0 x1 y0 y1 : ℕ) : Bool :=
  pat.all fun r => decide (x0 ≤ (r.1 + q).1 + B.OX ∧ (r.1 + q).1 + B.OX < x1 ∧
    y0 ≤ (r.1 + q).2 + B.OY ∧ (r.1 + q).2 + B.OY < y1 ∧ r.2 < B.K)

theorem patNat_testBit {B : Box} {q : ℤ × ℤ} {pat : List Tile} {x0 x1 y0 y1 : ℕ}
    (hin : patIn B q pat x0 x1 y0 y1 = true) (hx1 : x1 ≤ B.WD) {x y u : ℕ}
    (hx : x < B.WD) (hu : u < B.K) :
    (patNat B q pat).testBit (B.idx x y u) = decide ((B.cell x y - q, u) ∈ pat) := by
  unfold patNat
  rw [testBit_foldl]
  simp only [Nat.zero_testBit, Bool.false_or]
  unfold patIn at hin
  simp only [List.all_eq_true, decide_eq_true_eq] at hin
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, he⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hin r hr
    unfold Box.ridx at he
    obtain ⟨ex, ey, eu⟩ := B.idx_inj (by omega) hx h5 hu he
    have : (B.cell x y - q, u) = r := by
      obtain ⟨⟨a, b⟩, w⟩ := r
      simp only [Box.cell, Prod.fst_add, Prod.snd_add] at ex ey eu h1 h3 ⊢
      subst eu
      ext <;> (simp; try omega)
    rw [this]; exact hr
  · intro hr
    refine ⟨_, hr, ?_⟩
    unfold Box.ridx
    simp only [Box.cell, sub_add_cancel]
    congr 1

/-- Check that, on the tiles of the cells of the sub-box `[x0, x1) × [y0, y1)` (box
coordinates) lying in the region `A` translated to the ant, the black tiles are exactly the
tiles of `pat` (relative to the ant), and that `pat` lies in the sub-box. -/
def checkReg (B : Box) (e : FS) (A : ℤ × ℤ → Bool) (pat : List Tile)
    (x0 x1 y0 y1 : ℕ) : Bool :=
  let q := B.cell e.px e.py
  let MP := patNat B q pat
  ((List.range' x0 (x1 - x0)).all fun x => (List.range' y0 (y1 - y0)).all fun y =>
    !(A (B.cell x y - q)) || (List.range B.K).all fun u =>
      (e.M.testBit (B.idx x y u) == MP.testBit (B.idx x y u))) &&
  patIn B q pat x0 x1 y0 y1

theorem agree_of_checkReg (tt dd : ℕ) {B : Box} {s : Ant} {e : FS} (h : Rep B s e)
    {A : ℤ × ℤ → Bool} {pat : List Tile} {x0 x1 y0 y1 : ℕ}
    (hc : checkReg B e A pat x0 x1 y0 y1 = true)
    (hx1 : x1 ≤ B.WD) (hy1 : y1 ≤ B.HT)
    (hcov : ∀ c : ℤ × ℤ, A (c - B.cell e.px e.py) = true → 0 ≤ c.1 + B.OX → c.1 + B.OX < B.WD →
      0 ≤ c.2 + B.OY → c.2 + B.OY < B.HT →
      x0 ≤ c.1 + B.OX ∧ c.1 + B.OX < x1 ∧ y0 ≤ c.2 + B.OY ∧ c.2 + B.OY < y1) :
    Agree (reg (fun c => A c = true) s.p) s.blk (shift s.p ⟨pat.toFinset, 0, tt, dd⟩).blk := by
  obtain ⟨hx, hy, hp, -, -, -, -, hm⟩ := h
  unfold checkReg at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range'_1, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hc
  obtain ⟨hcells, hin⟩ := hc
  have hpat := hin
  unfold patIn at hpat
  simp only [List.all_eq_true, decide_eq_true_eq] at hpat
  rintro ⟨c, u⟩ hcA
  simp only [reg] at hcA
  rw [mem_shift_blk, List.mem_toFinset, hm, hp]
  rw [hp] at hcA
  simp only
  by_cases hbox : 0 ≤ c.1 + B.OX ∧ c.1 + B.OX < B.WD ∧ 0 ≤ c.2 + B.OY ∧ c.2 + B.OY < B.HT
  · obtain ⟨h1, h2, h3, h4⟩ := hbox
    obtain ⟨g1, g2, g3, g4⟩ := hcov c hcA h1 h2 h3 h4
    set x := (c.1 + B.OX).toNat
    set y := (c.2 + B.OY).toNat
    have hcxy : c = B.cell x y := by
      simp only [Box.cell, x, y]; ext <;> simp <;> omega
    have := hcells x ⟨by omega, by omega⟩ y ⟨by omega, by omega⟩
    rw [← hcxy] at this
    rcases this with hA | hbit
    · rw [hA] at hcA; exact absurd hcA (by simp)
    by_cases hu : u < B.K
    · have hb := hbit u hu
      rw [patNat_testBit hin hx1 (by omega) hu, ← hcxy] at hb
      constructor
      · rintro ⟨x', y', hx', hy', -, hc', hb'⟩
        rw [hcxy] at hc'
        obtain ⟨rfl, rfl⟩ := B.cell_inj hc'
        rw [hb'] at hb; simpa using hb.symm
      · intro hpm
        exact ⟨x, y, by omega, by omega, hu, hcxy, by rw [hb]; simpa using hpm⟩
    · constructor
      · rintro ⟨x', y', hx', hy', hu', -⟩; exact absurd hu' hu
      · intro hpm
        have := hpat _ hpm
        exact absurd this.2.2.2.2 hu
  · constructor
    · rintro ⟨x', y', hx', hy', -, rfl, -⟩
      exact absurd ⟨by simp [Box.cell], by simp [Box.cell]; omega, by simp [Box.cell],
        by simp [Box.cell]; omega⟩ hbox
    · intro hpm
      have := hpat _ hpm
      simp only [sub_add_cancel] at this
      exact absurd ⟨by omega, by omega, by omega, by omega⟩ hbox

end Tiling
