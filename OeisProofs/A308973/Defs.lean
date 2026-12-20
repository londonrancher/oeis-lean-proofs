import OeisProofs.Tiling.Basic

/-!
# OEIS A308973: Langton's ant on the truncated square tiling (4.8.8)

"Langton's ant on a truncated square tiling: number of black cells after n moves of the ant when
starting on an octagon" (facing an edge shared with another octagon). Felix Fröhlich; FORMULA by
Rémy Sigrist (Jul 21 2019): "a(n + 12) = a(n) + 6 for any n >= 34".

## Sigrist's program (`a308973.gp.txt`), transcribed

The PARI program places octagons at the Gaussian integers with both coordinates even and squares
at those with both coordinates odd. Starting with `z = 0`, `d = I` and all cells white, each move
does `f = flip(z)` (the new colour: `f = 1` iff the cell was white), and then

    if (real(z)%2==0, if (f, d *= 1+I, d *= 1-I), if (f, d *= I, d *= -I));
    d /= gcd(real(d),imag(d));
    if (real(z)%2==0, if (abs(d)==1, z += 2*d, z += d), z += d)

`GAnt`/`gstep` below is a literal transcription (Gaussian integers as pairs; `abs(d)==1` is
`norm d = 1`). `a308973 n` is the number of black cells after `n` moves. `Tiling.run tr` is the
table-driven model used for the proofs; `a308973_eq` shows the two agree for every `n`.
-/

namespace OeisA308973

/-! ## The literal model -/

/-- Multiplication of Gaussian integers written as pairs. -/
def gmul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Division of `d` by `gcd(real(d), imag(d))`. -/
def gnorm (d : ℤ × ℤ) : ℤ × ℤ :=
  ((d.1 / (Int.gcd d.1 d.2 : ℤ)), (d.2 / (Int.gcd d.1 d.2 : ℤ)))

/-- The state of the program: black cells, position `z`, direction `d`. -/
structure GAnt where
  blk : Finset (ℤ × ℤ)
  z : ℤ × ℤ
  d : ℤ × ℤ
deriving DecidableEq

/-- One iteration of the program's loop. -/
def gstep (s : GAnt) : GAnt :=
  let f : Bool := decide (s.z ∉ s.blk)
  let blk := if f then insert s.z s.blk else s.blk.erase s.z
  let oct : Bool := decide (s.z.1 % 2 = 0)
  let d1 := if oct then (if f then gmul s.d (1, 1) else gmul s.d (1, -1))
    else (if f then gmul s.d (0, 1) else gmul s.d (0, -1))
  let d2 := gnorm d1
  let z := if oct then (if d2.1 ^ 2 + d2.2 ^ 2 = 1 then s.z + 2 • d2 else s.z + d2) else s.z + d2
  ⟨blk, z, d2⟩

/-- `n` iterations from the start `z = 0`, `d = I`. -/
def grun : ℕ → GAnt
  | 0 => ⟨∅, 0, (0, 1)⟩
  | n + 1 => gstep (grun n)

/-- **A308973**: the number of black cells after `n` moves. -/
def a308973 (n : ℕ) : ℕ := (grun n).blk.card

/-! ## The table-driven model

Tile types: `0` = octagon (the octagon of the lattice cell `(i, j)` is the program's cell
`(2i, 2j)`), `1` = square (the program's cell `(2i+1, 2j+1)`). The heading `d < 8` stands for the
program's direction `u8 d` (`d` times 45 degrees). -/

/-- The direction `k · 45°` as the program's normalized Gaussian integer. -/
def u8 (k : ℕ) : ℤ × ℤ :=
  match k with
  | 0 => (1, 0) | 1 => (1, 1) | 2 => (0, 1) | 3 => (-1, 1)
  | 4 => (-1, 0) | 5 => (-1, -1) | 6 => (0, -1) | _ => (1, -1)

/-- The transition table. -/
def tr (t d : ℕ) (b : Bool) : (ℤ × ℤ) × ℕ × ℕ :=
  if t = 0 then
    let k := if b then (d + 7) % 8 else (d + 1) % 8
    match k with
    | 0 => ((1, 0), 0, 0) | 2 => ((0, 1), 0, 2) | 4 => ((-1, 0), 0, 4) | 6 => ((0, -1), 0, 6)
    | 1 => ((0, 0), 1, 1) | 3 => ((-1, 0), 1, 3) | 5 => ((-1, -1), 1, 5) | _ => ((0, -1), 1, 7)
  else
    let k := if b then (d + 6) % 8 else (d + 2) % 8
    match k with
    | 1 => ((1, 1), 0, 1) | 3 => ((0, 1), 0, 3) | 5 => ((0, 0), 0, 5) | 7 => ((1, 0), 0, 7)
    | _ => ((0, 0), 1, k)

/-- The start: empty tiling, octagon of cell `0`, heading north (`I`). -/
def start : Tiling.Ant := ⟨∅, 0, 0, 2⟩

/-! ## The two models agree -/

/-- The program's cell of a tile. -/
def emb (x : Tiling.Tile) : ℤ × ℤ := (2 * x.1.1 + x.2, 2 * x.1.2 + x.2)

/-- The program's state of a tiling state. -/
def toG (s : Tiling.Ant) : GAnt := ⟨s.blk.image emb, emb (s.p, s.t), u8 s.d⟩

/-- The invariant of the table model. -/
def Inv (s : Tiling.Ant) : Prop :=
  s.t ≤ 1 ∧ s.d < 8 ∧ (s.t = 1 → s.d % 2 = 1) ∧ ∀ x ∈ s.blk, x.2 ≤ 1

theorem emb_inj {x y : Tiling.Tile} (hx : x.2 ≤ 1) (hy : y.2 ≤ 1) (h : emb x = emb y) : x = y := by
  obtain ⟨⟨a, b⟩, t⟩ := x
  obtain ⟨⟨a', b'⟩, t'⟩ := y
  simp only [emb, Prod.mk.injEq] at h hx hy ⊢
  omega

/-- The finite case check behind `step_toG`. -/
def caseOK (t d : ℕ) (b : Bool) : Bool :=
  let r := tr t d b
  let fac : ℤ × ℤ := if t = 0 then (if b then (1, -1) else (1, 1)) else (if b then (0, -1) else (0, 1))
  let d2 := gnorm (gmul (u8 d) fac)
  let mv := if t = 0 then (if d2.1 ^ 2 + d2.2 ^ 2 = 1 then 2 • d2 else d2) else d2
  d2 == u8 r.2.2 &&
  mv == (2 * r.1.1 + (r.2.1 : ℤ) - t, 2 * r.1.2 + (r.2.1 : ℤ) - t) &&
  decide (r.2.1 ≤ 1 ∧ r.2.2 < 8 ∧ (r.2.1 = 1 → r.2.2 % 2 = 1))

theorem caseOK_all : ∀ t < 2, ∀ d < 8, ∀ b : Bool, (t = 1 → d % 2 = 1) → caseOK t d b = true := by
  decide +kernel

theorem step_toG (s : Tiling.Ant) (h : Inv s) :
    Inv (Tiling.step tr s) ∧ toG (Tiling.step tr s) = gstep (toG s) := by
  obtain ⟨ht, hd, hsq, hb⟩ := h
  have hmem : emb (s.p, s.t) ∈ s.blk.image emb ↔ (s.p, s.t) ∈ s.blk := by
    constructor
    · intro hm
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hm
      rwa [emb_inj (hb x hx) ht he] at hx
    · intro hm; exact Finset.mem_image_of_mem _ hm
  have hpar : (emb (s.p, s.t)).1 % 2 = 0 ↔ s.t = 0 := by
    simp only [emb]; omega
  have hc := caseOK_all s.t (by omega) s.d hd (decide ((s.p, s.t) ∈ s.blk)) hsq
  unfold caseOK at hc
  set b := decide ((s.p, s.t) ∈ s.blk) with hbdef
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨hd2, hmv⟩, ht', hd', hsq'⟩ := hc
  have hstep : Tiling.step tr s = ⟨if b then s.blk.erase (s.p, s.t) else insert (s.p, s.t) s.blk,
      s.p + (tr s.t s.d b).1, (tr s.t s.d b).2.1, (tr s.t s.d b).2.2⟩ := by
    unfold Tiling.step
    by_cases hin : (s.p, s.t) ∈ s.blk
    · have : b = true := by simp [hbdef, hin]
      simp only [hin, ↓reduceIte, this]
    · have : b = false := by simp [hbdef, hin]
      simp only [hin, ↓reduceIte, this, Bool.false_eq_true]
  rw [hstep]
  refine ⟨⟨ht', hd', hsq', ?_⟩, ?_⟩
  · intro x hx
    by_cases hbb : b = true
    · simp only [hbb, ↓reduceIte, Finset.mem_erase] at hx; exact hb x hx.2
    · simp only [hbb, ↓reduceIte, Finset.mem_insert, Bool.false_eq_true] at hx
      rcases hx with rfl | hx
      · exact ht
      · exact hb x hx
  · unfold gstep toG
    simp only
    have hf : decide (emb (s.p, s.t) ∉ s.blk.image emb) = !b := by
      rw [hbdef]; simp [hmem]
    rw [hf]
    have hoct : decide ((emb (s.p, s.t)).1 % 2 = 0) = decide (s.t = 0) := by
      simp only [hpar]
    rw [hoct]
    have hfac : (if decide (s.t = 0) = true then (if (!b) = true then gmul (u8 s.d) (1, 1)
          else gmul (u8 s.d) (1, -1))
        else (if (!b) = true then gmul (u8 s.d) (0, 1) else gmul (u8 s.d) (0, -1))) =
        gmul (u8 s.d) (if s.t = 0 then (if b then (1, -1) else (1, 1))
          else (if b then (0, -1) else (0, 1))) := by
      by_cases h0 : s.t = 0 <;> cases b <;> simp [h0]
    rw [hfac, hd2]
    congr 1
    · ext x
      by_cases hbb : b = true
      · simp only [hbb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Finset.mem_erase,
          Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
          refine ⟨fun he => hne (emb_inj (hb y hy) ht he), y, hy, rfl⟩
        · rintro ⟨hne, y, hy, rfl⟩
          exact ⟨y, ⟨fun he => hne (by rw [he]), hy⟩, rfl⟩
      · simp only [Bool.not_eq_true] at hbb
        simp only [hbb, Bool.not_false, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
          Bool.false_eq_true]
        constructor
        · rintro ⟨y, rfl | hy, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨y, hy, rfl⟩
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact ⟨_, Or.inl rfl, rfl⟩
          · exact ⟨y, Or.inr hy, rfl⟩
    · have hmv' : (if decide (s.t = 0) = true then
          (if (u8 (tr s.t s.d b).2.2).1 ^ 2 + (u8 (tr s.t s.d b).2.2).2 ^ 2 = 1 then
            emb (s.p, s.t) + 2 • u8 (tr s.t s.d b).2.2 else emb (s.p, s.t) + u8 (tr s.t s.d b).2.2)
          else emb (s.p, s.t) + u8 (tr s.t s.d b).2.2) =
          emb (s.p, s.t) + (if s.t = 0 then
            (if (u8 (tr s.t s.d b).2.2).1 ^ 2 + (u8 (tr s.t s.d b).2.2).2 ^ 2 = 1 then
              2 • u8 (tr s.t s.d b).2.2 else u8 (tr s.t s.d b).2.2) else u8 (tr s.t s.d b).2.2) := by
        by_cases h0 : s.t = 0
        · simp only [h0, decide_true, ↓reduceIte]
          split_ifs <;> rfl
        · simp only [h0, decide_false, ↓reduceIte, Bool.false_eq_true]
      rw [hd2] at hmv
      rw [hmv', hmv]
      simp only [emb, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Prod.mk.injEq]
      constructor <;> ring

theorem inv_start : Inv start := ⟨by simp [start], by simp [start], by simp [start], by simp [start]⟩

theorem run_toG : ∀ n, Inv (Tiling.run tr start n) ∧ toG (Tiling.run tr start n) = grun n := by
  intro n
  induction n with
  | zero => exact ⟨inv_start, by decide +kernel⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := step_toG _ ih.1
    exact ⟨h1, by rw [Tiling.run_succ, h2, ih.2]; rfl⟩

/-- The literal model and the table model have the same number of black cells. -/
theorem a308973_eq (n : ℕ) : a308973 n = (Tiling.run tr start n).blk.card := by
  rw [a308973, ← (run_toG n).2]
  simp only [toG]
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  exact emb_inj ((run_toG n).1.2.2.2 x hx) ((run_toG n).1.2.2.2 y hy) he

set_option maxRecDepth 100000 in
/-- The DATA of A308973 as shown on the OEIS page (`a(0..68)`), computed with the literal
model. -/
theorem a308973_values : (List.range 69).map a308973 =
    [0, 1, 2, 3, 4, 5, 6, 5, 6, 7, 8, 9, 8, 7, 8, 9, 10, 11, 10, 11, 10, 9, 10, 11, 12, 13, 14,
      15, 14, 15, 16, 17, 18, 17, 16, 17, 18, 17, 16, 17, 18, 19, 20, 21, 22, 21, 22, 23, 24, 23,
      22, 23, 24, 25, 26, 27, 28, 27, 28, 29, 30, 29, 28, 29, 30, 31, 32, 33, 34] := by
  decide +kernel

end OeisA308973
