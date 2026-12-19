import OeisProofs.Langton.Ant3

/-!
# An efficient executable model of the 3D ant (for kernel evaluation)

Box `[-OX, WX - OX) × [-OY, WY - OY) × [-OZ, WZ - OZ)`; cell `(x - OX, y - OY, z - OZ)` is bit
`x + WX * (y + WY * z)`; its colour is `bit of M1 + 2 * bit of M2`. Frame vectors are coded
`0..5` = `+x, -x, +y, -y, +z, -z`.
-/

namespace Langton3

structure Box3 where
  WX : ℕ
  WY : ℕ
  WZ : ℕ
  OX : ℕ
  OY : ℕ
  OZ : ℕ

def Box3.idx (B : Box3) (x y z : ℕ) : ℕ := x + B.WX * (y + B.WY * z)

def Box3.cell (B : Box3) (x y z : ℕ) : V := ((x : ℤ) - B.OX, (y : ℤ) - B.OY, (z : ℤ) - B.OZ)

theorem idx2_inj {W a b a' b' : ℕ} (ha : a < W) (ha' : a' < W) (h : a + W * b = a' + W * b') :
    a = a' ∧ b = b' := by
  have h1 : (a + W * b) % W = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (a' + W * b') % W = a' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha']
  have haa : a = a' := by rw [← h1, ← h2, h]
  subst haa
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (by omega : W * b = W * b')⟩

theorem Box3.idx_inj (B : Box3) {x y z x' y' z' : ℕ} (hx : x < B.WX) (hx' : x' < B.WX)
    (hy : y < B.WY) (hy' : y' < B.WY) (h : B.idx x y z = B.idx x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h1, h2⟩ := idx2_inj hx hx' h
  obtain ⟨h3, h4⟩ := idx2_inj hy hy' h2
  exact ⟨h1, h3, h4⟩

theorem Box3.cell_inj (B : Box3) {x y z x' y' z' : ℕ} (h : B.cell x y z = B.cell x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  simp only [Box3.cell, Prod.mk.injEq] at h
  omega

/-- Frame vector codes. -/
def vec (c : ℕ) : V :=
  match c with
  | 0 => (1, 0, 0)
  | 1 => (-1, 0, 0)
  | 2 => (0, 1, 0)
  | 3 => (0, -1, 0)
  | 4 => (0, 0, 1)
  | _ => (0, 0, -1)

def negc (c : ℕ) : ℕ := if c % 2 = 0 then c + 1 else c - 1

theorem vec_negc {c : ℕ} (h : c < 6) : vec (negc c) = -vec c := by
  interval_cases c <;> rfl

theorem negc_lt {c : ℕ} (h : c < 6) : negc c < 6 := by
  interval_cases c <;> decide

def turnC (k f r u : ℕ) : ℕ × ℕ × ℕ :=
  if k = 0 then (r, negc f, u) else if k = 1 then (negc r, f, u)
  else if k = 2 then (u, r, negc f) else (negc u, r, f)

theorem turnC_spec {k f r u : ℕ} (hf : f < 6) (hr : r < 6) (hu : u < 6) :
    turn3 k (vec f) (vec r) (vec u) =
      (vec (turnC k f r u).1, vec (turnC k f r u).2.1, vec (turnC k f r u).2.2) ∧
    (turnC k f r u).1 < 6 ∧ (turnC k f r u).2.1 < 6 ∧ (turnC k f r u).2.2 < 6 := by
  unfold turn3 turnC
  split_ifs <;> simp [vec_negc, hf, hr, hu, negc_lt]

/-- The colour stored at bit `j`. -/
def bval (M1 M2 j : ℕ) : ℕ := (if M1.testBit j then 1 else 0) + (if M2.testBit j then 2 else 0)

theorem bval_flip (M1 M2 i j : ℕ) :
    bval (M1 ^^^ 2 ^ i) (if M1.testBit i then M2 ^^^ 2 ^ i else M2) j =
      if j = i then (bval M1 M2 i + 1) % 4 else bval M1 M2 j := by
  by_cases hj : j = i
  · subst hj
    unfold bval
    cases h1 : M1.testBit j <;> cases h2 : M2.testBit j <;>
      simp [Nat.testBit_xor, Nat.testBit_two_pow, h1, h2]
  · have hne : i ≠ j := Ne.symm hj
    have a2 : ∀ M : ℕ, (M ^^^ 2 ^ i).testBit j = M.testBit j := fun M => by
      simp [Nat.testBit_xor, Nat.testBit_two_pow, hne]
    unfold bval
    rw [if_neg hj, a2]
    cases M1.testBit i <;> simp [a2]

/-- Move one cell along code `f` inside the box. -/
def mv3 (B : Box3) (f x y z : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if f = 0 then (if x + 1 < B.WX then some (x + 1, y, z) else none)
  else if f = 1 then (if 0 < x then some (x - 1, y, z) else none)
  else if f = 2 then (if y + 1 < B.WY then some (x, y + 1, z) else none)
  else if f = 3 then (if 0 < y then some (x, y - 1, z) else none)
  else if f = 4 then (if z + 1 < B.WZ then some (x, y, z + 1) else none)
  else (if 0 < z then some (x, y, z - 1) else none)

theorem mv3_spec {B : Box3} {f x y z x' y' z' : ℕ} (hf : f < 6) (hx : x < B.WX) (hy : y < B.WY)
    (hz : z < B.WZ) (h : mv3 B f x y z = some (x', y', z')) :
    x' < B.WX ∧ y' < B.WY ∧ z' < B.WZ ∧ B.cell x' y' z' = B.cell x y z + vec f := by
  unfold mv3 at h
  split_ifs at h with h0 h0' h1 h1' h2 h2' h3 h3' h4 h4' h5 <;> try (simp at h; done)
  all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h)
  · subst h0; refine ⟨h0', hy, hz, ?_⟩; simp [Box3.cell, vec]; ring
  · subst h1; refine ⟨by omega, hy, hz, ?_⟩; simp [Box3.cell, vec]
    push_cast [Nat.cast_sub (by omega : 1 ≤ x)]; ring
  · subst h2; refine ⟨hx, h2', hz, ?_⟩; simp [Box3.cell, vec]; ring
  · subst h3; refine ⟨hx, by omega, hz, ?_⟩; simp [Box3.cell, vec]
    push_cast [Nat.cast_sub (by omega : 1 ≤ y)]; ring
  · subst h4; refine ⟨hx, hy, h4', ?_⟩; simp [Box3.cell, vec]; ring
  · have h5' : f = 5 := by omega
    subst h5'; refine ⟨hx, hy, by omega, ?_⟩; simp [Box3.cell, vec]
    push_cast [Nat.cast_sub (by omega : 1 ≤ z)]; ring

structure FS3 where
  x : ℕ
  y : ℕ
  z : ℕ
  f : ℕ
  r : ℕ
  u : ℕ
  M1 : ℕ
  M2 : ℕ
  c : ℕ
deriving DecidableEq

def fstep3 (B : Box3) (e : FS3) : Option FS3 :=
  let i := B.idx e.x e.y e.z
  let k := bval e.M1 e.M2 i
  let F := turnC k e.f e.r e.u
  let M1 := e.M1 ^^^ 2 ^ i
  let M2 := if e.M1.testBit i then e.M2 ^^^ 2 ^ i else e.M2
  let c := if k = 0 then e.c + 1 else if k = 1 then e.c - 1 else e.c
  match mv3 B F.1 e.x e.y e.z with
  | some (x, y, z) => some ⟨x, y, z, F.1, F.2.1, F.2.2, M1, M2, c⟩
  | none => none

def go3 (B : Box3) : ℕ → FS3 → Option FS3
  | 0, e => some e
  | n + 1, e =>
    match fstep3 B e with
    | none => none
    | some e' => go3 B n e'

def Rep3 (B : Box3) (s : Ant3) (e : FS3) : Prop :=
  e.x < B.WX ∧ e.y < B.WY ∧ e.z < B.WZ ∧ s.p = B.cell e.x e.y e.z ∧
    e.f < 6 ∧ e.r < 6 ∧ e.u < 6 ∧ s.fr = vec e.f ∧ s.rt = vec e.r ∧ s.up = vec e.u ∧
    e.c = s.b1.card ∧
    (∀ x y z, x < B.WX → y < B.WY → z < B.WZ →
      colour s (B.cell x y z) = bval e.M1 e.M2 (B.idx x y z)) ∧
    (∀ c, colour s c ≠ 0 → ∃ x y z, x < B.WX ∧ y < B.WY ∧ z < B.WZ ∧ c = B.cell x y z)

theorem fstep3_rep {B : Box3} {s : Ant3} {e e' : FS3} (h : Rep3 B s e)
    (hs : fstep3 B e = some e') : Rep3 B (step3 s) e' := by
  obtain ⟨hx, hy, hz, hp, hf, hr, hu, hfr, hrt, hup, hc, hcol, hout⟩ := h
  have hk : colour s s.p = bval e.M1 e.M2 (B.idx e.x e.y e.z) := by rw [hp]; exact hcol _ _ _ hx hy hz
  obtain ⟨htc, hf', hr', hu'⟩ := turnC_spec (k := bval e.M1 e.M2 (B.idx e.x e.y e.z)) hf hr hu
  have hframe := (step3_frame s).1
  rw [hk, hfr, hrt, hup, htc] at hframe
  simp only [Prod.mk.injEq] at hframe
  obtain ⟨e1, e2, e3⟩ := hframe
  have hcard := card_step3 s
  rw [hk] at hcard
  unfold fstep3 at hs
  simp only at hs
  rcases hm : mv3 B (turnC (bval e.M1 e.M2 (B.idx e.x e.y e.z)) e.f e.r e.u).1 e.x e.y e.z
    with _ | ⟨x', y', z'⟩
  · rw [hm] at hs; simp at hs
  rw [hm] at hs
  simp only [Option.some.injEq] at hs
  subst hs
  obtain ⟨hx', hy', hz', hcell⟩ := mv3_spec hf' hx hy hz hm
  refine ⟨hx', hy', hz', ?_, hf', hr', hu', e1, e2, e3, ?_, ?_, ?_⟩
  · rw [(step3_frame s).2, e1, hcell, hp]
  · have h1 : bval e.M1 e.M2 (B.idx e.x e.y e.z) = 1 → 1 ≤ s.b1.card := by
      intro h1
      have : s.p ∈ s.b1 := by rw [mem_b1_iff, hk, h1]
      exact Finset.card_pos.mpr ⟨_, this⟩
    generalize bval e.M1 e.M2 (B.idx e.x e.y e.z) = k at h1 hcard ⊢
    rcases (show k = 0 ∨ k = 1 ∨ (k ≠ 0 ∧ k ≠ 1) by omega) with g | g | ⟨g0, g1⟩
    · subst g; simp only [↓reduceIte] at hcard ⊢; omega
    · subst g; have := h1 rfl; simp only [↓reduceIte, one_ne_zero] at hcard ⊢; omega
    · simp only [g0, g1, ↓reduceIte] at hcard ⊢; omega
  · intro x y z hx2 hy2 hz2
    rw [colour_step3, bval_flip, hcol x y z hx2 hy2 hz2, ← hk, hp]
    by_cases hxy : x = e.x ∧ y = e.y ∧ z = e.z
    · obtain ⟨rfl, rfl, rfl⟩ := hxy; simp
    · have h1 : B.cell x y z ≠ B.cell e.x e.y e.z := fun h' => hxy (B.cell_inj h')
      have h2 : B.idx x y z ≠ B.idx e.x e.y e.z := fun h' => hxy (B.idx_inj hx2 hx hy2 hy h')
      simp [h1, h2]
  · intro c hc0
    rw [colour_step3] at hc0
    split_ifs at hc0 with hcp
    · exact ⟨e.x, e.y, e.z, hx, hy, hz, by rw [hcp, hp]⟩
    · exact hout c hc0

theorem go3_rep {B : Box3} : ∀ n {s : Ant3} {e e' : FS3}, Rep3 B s e →
    go3 B n e = some e' → Rep3 B (run3 s n) e' := by
  intro n
  induction n with
  | zero => intro s e e' h hg; simp only [go3, Option.some.injEq] at hg; subst hg; exact h
  | succ n ih =>
    intro s e e' h hg
    simp only [go3] at hg
    rcases hs : fstep3 B e with _ | e1
    · rw [hs] at hg; exact absurd hg (by simp)
    · rw [hs] at hg
      rw [run3_succ']
      exact ih (fstep3_rep h hs) hg

def go3pair (B : Box3) (ok : FS3 → FS3 → Bool) : ℕ → FS3 → FS3 → Bool
  | 0, e1, e2 => ok e1 e2
  | n + 1, e1, e2 => ok e1 e2 &&
    match fstep3 B e1, fstep3 B e2 with
    | some a, some b => go3pair B ok n a b
    | _, _ => false

theorem go3pair_spec {B : Box3} {ok : FS3 → FS3 → Bool} : ∀ n {s1 s2 : Ant3} {e1 e2 : FS3},
    go3pair B ok n e1 e2 = true → Rep3 B s1 e1 → Rep3 B s2 e2 →
    ∀ j ≤ n, ∃ a b, Rep3 B (run3 s1 j) a ∧ Rep3 B (run3 s2 j) b ∧ ok a b = true := by
  intro n
  induction n with
  | zero =>
    intro s1 s2 e1 e2 hg h1 h2 j hj
    obtain rfl : j = 0 := by omega
    exact ⟨e1, e2, h1, h2, hg⟩
  | succ n ih =>
    intro s1 s2 e1 e2 hg h1 h2 j hj
    simp only [go3pair, Bool.and_eq_true] at hg
    obtain ⟨hok, hg⟩ := hg
    rcases j with _ | j
    · exact ⟨e1, e2, h1, h2, hok⟩
    rcases hs1 : fstep3 B e1 with _ | a
    · rw [hs1] at hg; exact absurd hg (by simp)
    rcases hs2 : fstep3 B e2 with _ | b
    · rw [hs1, hs2] at hg; exact absurd hg (by simp)
    rw [hs1, hs2] at hg
    rw [run3_succ', run3_succ']
    exact ih hg (fstep3_rep h1 hs1) (fstep3_rep h2 hs2) j (by omega)

/-- Check the colours on the sub-box `[x0,x1) × [y0,y1) × [z0,z1)` cells lying in the region
`A` (relative to the ant) against the canonical pattern `G` (relative), and that `G`'s non-white
cells lie in the sub-box. -/
def patAnt (L1 L2 L3 : List V) (fr rt up : V) : Ant3 :=
  ⟨L1.toFinset, L2.toFinset, L3.toFinset, 0, fr, rt, up⟩

def checkReg3 (B : Box3) (e : FS3) (A : V → Bool) (L1 L2 L3 : List V)
    (x0 x1 y0 y1 z0 z1 : ℕ) : Bool :=
  let q := B.cell e.x e.y e.z
  ((List.range' x0 (x1 - x0)).all fun x => (List.range' y0 (y1 - y0)).all fun y =>
    (List.range' z0 (z1 - z0)).all fun z =>
      !(A (B.cell x y z - q)) ||
        (bval e.M1 e.M2 (B.idx x y z) == colour (patAnt L1 L2 L3 0 0 0) (B.cell x y z - q))) &&
  ((L1 ++ L2 ++ L3).all fun r => decide (x0 ≤ (r + q).1 + B.OX ∧
    (r + q).1 + B.OX < x1 ∧ y0 ≤ (r + q).2.1 + B.OY ∧ (r + q).2.1 + B.OY < y1 ∧
    z0 ≤ (r + q).2.2 + B.OZ ∧ (r + q).2.2 + B.OZ < z1))

theorem agree_of_checkReg3 {B : Box3} {s : Ant3} {e : FS3} (h : Rep3 B s e) {A : V → Bool}
    {L1 L2 L3 : List V} (fr rt up : V) {x0 x1 y0 y1 z0 z1 : ℕ}
    (hc : checkReg3 B e A L1 L2 L3 x0 x1 y0 y1 z0 z1 = true)
    (hx1 : x1 ≤ B.WX) (hy1 : y1 ≤ B.WY) (hz1 : z1 ≤ B.WZ)
    (hcov : ∀ c : V, A (c - B.cell e.x e.y e.z) = true → 0 ≤ c.1 + B.OX → c.1 + B.OX < B.WX →
      0 ≤ c.2.1 + B.OY → c.2.1 + B.OY < B.WY → 0 ≤ c.2.2 + B.OZ → c.2.2 + B.OZ < B.WZ →
      x0 ≤ c.1 + B.OX ∧ c.1 + B.OX < x1 ∧ y0 ≤ c.2.1 + B.OY ∧ c.2.1 + B.OY < y1 ∧
        z0 ≤ c.2.2 + B.OZ ∧ c.2.2 + B.OZ < z1) :
    Agree (reg (fun c => A c = true) s.p) s (shift s.p (patAnt L1 L2 L3 fr rt up)) := by
  obtain ⟨hx, hy, hz, hp, -, -, -, -, -, -, -, hcol, hout⟩ := h
  unfold checkReg3 at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq, decide_eq_true_eq, List.mem_append] at hc
  obtain ⟨hcells, hpat⟩ := hc
  intro c hcA
  simp only [reg] at hcA
  rw [colour_shift, hp]
  rw [hp] at hcA
  by_cases hin : 0 ≤ c.1 + B.OX ∧ c.1 + B.OX < B.WX ∧ 0 ≤ c.2.1 + B.OY ∧ c.2.1 + B.OY < B.WY ∧
      0 ≤ c.2.2 + B.OZ ∧ c.2.2 + B.OZ < B.WZ
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hin
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hcov c hcA h1 h2 h3 h4 h5 h6
    set x := (c.1 + B.OX).toNat
    set y := (c.2.1 + B.OY).toNat
    set z := (c.2.2 + B.OZ).toNat
    have hcxyz : c = B.cell x y z := by
      simp only [Box3.cell, x, y, z]; ext <;> simp <;> omega
    have := hcells x ⟨by omega, by omega⟩ y ⟨by omega, by omega⟩ z ⟨by omega, by omega⟩
    rw [← hcxyz] at this
    rcases this with hA | hbit
    · rw [hA] at hcA; exact absurd hcA (by simp)
    rw [hcxyz, hcol x y z (by omega) (by omega) (by omega), ← hcxyz, hbit]
    rfl
  · have h0 : colour s c = 0 := by
      by_contra hne
      obtain ⟨x, y, z, hx', hy', hz', rfl⟩ := hout c hne
      exact hin ⟨by simp only [Box3.cell]; omega, by simp only [Box3.cell]; omega,
        by simp only [Box3.cell]; omega, by simp only [Box3.cell]; omega,
        by simp only [Box3.cell]; omega, by simp only [Box3.cell]; omega⟩
    rw [h0]
    by_contra hne
    have hmem : c - B.cell e.x e.y e.z ∈ L1 ∨ c - B.cell e.x e.y e.z ∈ L2 ∨
        c - B.cell e.x e.y e.z ∈ L3 := by
      unfold colour colourOf patAnt at hne
      simp only [List.mem_toFinset] at hne
      split_ifs at hne with k1 k2 k3 <;> simp_all
    have := hpat _ (by tauto)
    simp only [sub_add_cancel] at this
    exact hin ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end Langton3
