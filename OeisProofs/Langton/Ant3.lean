import Mathlib.Tactic

/-!
# Langton's ant on `ℤ³` with four colours (OEIS A325953 and relatives)

Colours: `0` white, `1` black, `2` blue, `3` yellow. The non-white cells are kept in three finite
sets `b1` (black), `b2` (blue), `b3` (yellow); the colour of a cell is read off by
`colour` (first set containing it). The ant carries an orthonormal frame `fr` (forward), `rt`
(right), `up`.

One move (as in Charlie Neder's program for A325953): read the colour `k` of the ant's cell;
turn: white `fr, rt := rt, -fr`; black `fr, rt := -rt, fr`; blue `fr, up := up, -fr`;
yellow `fr, up := -up, fr`; the cell's colour becomes `k + 1 mod 4`; move to `p + fr`.

`colour_step3` shows that the set representation implements exactly this colour update.
The second half proves the generic highway lemma `highway3` (as `Langton.highway` in 2D).
-/

namespace Langton3

abbrev V := ℤ × ℤ × ℤ

/-- A state of the 3D ant. -/
structure Ant3 where
  b1 : Finset V
  b2 : Finset V
  b3 : Finset V
  p : V
  fr : V
  rt : V
  up : V
deriving DecidableEq

/-- The colour of cell `c` given the three colour classes. -/
def colourOf (b1 b2 b3 : Finset V) (c : V) : ℕ :=
  if c ∈ b1 then 1 else if c ∈ b2 then 2 else if c ∈ b3 then 3 else 0

/-- The colour of cell `c`. -/
def colour (s : Ant3) (c : V) : ℕ := colourOf s.b1 s.b2 s.b3 c

/-- The new frame `(fr, rt, up)` on a cell of colour `k`. -/
def turn3 (k : ℕ) (fr rt up : V) : V × V × V :=
  if k = 0 then (rt, -fr, up) else if k = 1 then (-rt, fr, up)
  else if k = 2 then (up, rt, -fr) else (-up, rt, fr)

/-- The new colour classes after recolouring cell `p` of colour `k`. -/
def recol (k : ℕ) (p : V) (b1 b2 b3 : Finset V) : Finset V × Finset V × Finset V :=
  if k = 0 then (insert p b1, b2, b3) else if k = 1 then (b1.erase p, insert p b2, b3)
  else if k = 2 then (b1, b2.erase p, insert p b3) else (b1, b2, b3.erase p)

/-- One move. -/
def step3 (s : Ant3) : Ant3 :=
  ⟨(recol (colour s s.p) s.p s.b1 s.b2 s.b3).1, (recol (colour s s.p) s.p s.b1 s.b2 s.b3).2.1,
    (recol (colour s s.p) s.p s.b1 s.b2 s.b3).2.2,
    s.p + (turn3 (colour s s.p) s.fr s.rt s.up).1, (turn3 (colour s s.p) s.fr s.rt s.up).1,
    (turn3 (colour s s.p) s.fr s.rt s.up).2.1, (turn3 (colour s s.p) s.fr s.rt s.up).2.2⟩

/-- `n` moves. -/
def run3 (s : Ant3) : ℕ → Ant3
  | 0 => s
  | n + 1 => step3 (run3 s n)

theorem run3_succ (s : Ant3) (n : ℕ) : run3 s (n + 1) = step3 (run3 s n) := rfl

theorem run3_add (s : Ant3) (m n : ℕ) : run3 s (m + n) = run3 (run3 s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, run3_succ, run3_succ, ih]

theorem run3_succ' (s : Ant3) (n : ℕ) : run3 s (n + 1) = run3 (step3 s) n := by
  rw [Nat.add_comm, run3_add]; rfl

theorem colourOf_lt (b1 b2 b3 : Finset V) (c : V) : colourOf b1 b2 b3 c < 4 := by
  unfold colourOf; split_ifs <;> norm_num

theorem colour_lt (s : Ant3) (c : V) : colour s c < 4 := colourOf_lt _ _ _ _

theorem mem_b1_iff (s : Ant3) (c : V) : c ∈ s.b1 ↔ colour s c = 1 := by
  unfold colour colourOf; split_ifs <;> simp_all

theorem colourOf_recol (p c : V) (b1 b2 b3 : Finset V) :
    colourOf (recol (colourOf b1 b2 b3 p) p b1 b2 b3).1 (recol (colourOf b1 b2 b3 p) p b1 b2 b3).2.1
      (recol (colourOf b1 b2 b3 p) p b1 b2 b3).2.2 c =
      if c = p then (colourOf b1 b2 b3 p + 1) % 4 else colourOf b1 b2 b3 c := by
  by_cases hc : c = p
  · subst hc
    by_cases h1 : c ∈ b1
    · simp [colourOf, recol, h1]
    by_cases h2 : c ∈ b2
    · simp [colourOf, recol, h1, h2]
    by_cases h3 : c ∈ b3
    · simp [colourOf, recol, h1, h2, h3]
    · simp [colourOf, recol, h1, h2, h3]
  · rw [if_neg hc]
    unfold recol
    split_ifs <;> simp [colourOf, Finset.mem_insert, Finset.mem_erase, hc]

/-- **Faithfulness**: one move changes the colour of the ant's cell from `k` to `k + 1 mod 4`
and no other colour. -/
theorem colour_step3 (s : Ant3) (c : V) :
    colour (step3 s) c = if c = s.p then (colour s s.p + 1) % 4 else colour s c :=
  colourOf_recol s.p c s.b1 s.b2 s.b3

/-- The frame after a move. -/
theorem step3_frame (s : Ant3) :
    ((step3 s).fr, (step3 s).rt, (step3 s).up) = turn3 (colour s s.p) s.fr s.rt s.up ∧
      (step3 s).p = s.p + (step3 s).fr := ⟨rfl, rfl⟩

/-- The black-cell count after a move. -/
theorem card_step3 (s : Ant3) :
    ((step3 s).b1.card : ℤ) = s.b1.card +
      if colour s s.p = 0 then 1 else if colour s s.p = 1 then -1 else 0 := by
  have e1 := mem_b1_iff s s.p
  show (((recol (colour s s.p) s.p s.b1 s.b2 s.b3).1.card : ℕ) : ℤ) = _
  unfold recol
  split_ifs with h0 h1 h2
  · have : s.p ∉ s.b1 := by rw [e1, h0]; norm_num
    rw [Finset.card_insert_of_notMem this]; push_cast; ring
  · have : s.p ∈ s.b1 := by rw [e1]; exact h1
    rw [Finset.card_erase_of_mem this]
    have : 0 < s.b1.card := Finset.card_pos.mpr ⟨_, this⟩
    push_cast [Nat.cast_sub (by omega : 1 ≤ s.b1.card)]; ring
  · simp
  · simp

/-! ## Translation -/

def shift (v : V) (s : Ant3) : Ant3 :=
  ⟨s.b1.map (addRightEmbedding v), s.b2.map (addRightEmbedding v),
    s.b3.map (addRightEmbedding v), s.p + v, s.fr, s.rt, s.up⟩

theorem mem_map_add {v c : V} {b : Finset V} : c ∈ b.map (addRightEmbedding v) ↔ c - v ∈ b := by
  simp only [Finset.mem_map, addRightEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨c - v, h, by abel⟩

theorem colour_shift (v : V) (s : Ant3) (c : V) : colour (shift v s) c = colour s (c - v) := by
  simp only [colour, colourOf, shift, mem_map_add]

theorem map_insert_add (v a : V) (b : Finset V) :
    (insert a b).map (addRightEmbedding v) = insert (a + v) (b.map (addRightEmbedding v)) := by
  ext c; simp only [mem_map_add, Finset.mem_insert, sub_eq_iff_eq_add]

theorem map_erase_add (v a : V) (b : Finset V) :
    (b.erase a).map (addRightEmbedding v) = (b.map (addRightEmbedding v)).erase (a + v) := by
  ext c; simp only [mem_map_add, Finset.mem_erase, sub_eq_iff_eq_add, ne_eq]

theorem recol_map (k : ℕ) (v p : V) (b1 b2 b3 : Finset V) :
    recol k (p + v) (b1.map (addRightEmbedding v)) (b2.map (addRightEmbedding v))
        (b3.map (addRightEmbedding v)) =
      ((recol k p b1 b2 b3).1.map (addRightEmbedding v),
        (recol k p b1 b2 b3).2.1.map (addRightEmbedding v),
        (recol k p b1 b2 b3).2.2.map (addRightEmbedding v)) := by
  unfold recol; split_ifs <;> simp [map_insert_add, map_erase_add]

theorem step3_shift (v : V) (s : Ant3) : step3 (shift v s) = shift v (step3 s) := by
  have hc : colour (shift v s) (shift v s).p = colour s s.p := by
    rw [colour_shift]; simp [shift]
  unfold step3
  rw [hc]
  simp only [shift]
  rw [recol_map]
  congr 1; abel

theorem run3_shift (v : V) (s : Ant3) (n : ℕ) : run3 (shift v s) n = shift v (run3 s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run3_succ, run3_succ, ih, step3_shift]

theorem card_shift (v : V) (s : Ant3) : (shift v s).b1.card = s.b1.card := by simp [shift]

/-! ## Agreement on a region -/

/-- Same colours on `R`. -/
def Agree (R : V → Prop) (s t : Ant3) : Prop := ∀ c, R c → colour s c = colour t c

/-- Same position and frame, same colours on `R`. -/
def Equiv (R : V → Prop) (s t : Ant3) : Prop :=
  s.p = t.p ∧ s.fr = t.fr ∧ s.rt = t.rt ∧ s.up = t.up ∧ Agree R s t

theorem step3_equiv {R : V → Prop} {s t : Ant3} (h : Equiv R s t) (hp : R t.p) :
    Equiv R (step3 s) (step3 t) ∧ colour s s.p = colour t t.p := by
  obtain ⟨hp', hf, hr, hu, ha⟩ := h
  have hc : colour s s.p = colour t t.p := by rw [hp']; exact ha _ hp
  refine ⟨⟨?_, ?_, ?_, ?_, fun c hcR => ?_⟩, hc⟩
  · rw [(step3_frame s).2, (step3_frame t).2, hp']
    congr 1
    have := congrArg Prod.fst (step3_frame s).1
    have h2 := congrArg Prod.fst (step3_frame t).1
    simp only at this h2; rw [this, h2, hc, hf, hr, hu]
  · have := congrArg Prod.fst (step3_frame s).1
    have h2 := congrArg Prod.fst (step3_frame t).1
    simp only at this h2; rw [this, h2, hc, hf, hr, hu]
  · have := congrArg (fun x => x.2.1) (step3_frame s).1
    have h2 := congrArg (fun x => x.2.1) (step3_frame t).1
    simp only at this h2; rw [this, h2, hc, hf, hr, hu]
  · have := congrArg (fun x => x.2.2) (step3_frame s).1
    have h2 := congrArg (fun x => x.2.2) (step3_frame t).1
    simp only at this h2; rw [this, h2, hc, hf, hr, hu]
  · have hc' := hc
    rw [hp'] at hc'
    rw [colour_step3, colour_step3, hp', hc', ha c hcR]

theorem run3_equiv {R : V → Prop} {s t : Ant3} (h : Equiv R s t) :
    ∀ m, (∀ i < m, R (run3 t i).p) →
      Equiv R (run3 s m) (run3 t m) ∧
        ((run3 s m).b1.card : ℤ) - s.b1.card = (run3 t m).b1.card - t.b1.card := by
  intro m
  induction m with
  | zero => intro _; exact ⟨h, by simp [run3]⟩
  | succ m ih =>
    intro htr
    obtain ⟨he, hc⟩ := ih (fun i hi => htr i (by omega))
    obtain ⟨he', hcol⟩ := step3_equiv he (htr m (by omega))
    refine ⟨he', ?_⟩
    rw [run3_succ, run3_succ, card_step3, card_step3, hcol]
    linarith

theorem Equiv.refl (R : V → Prop) (s : Ant3) : Equiv R s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Equiv.trans {R : V → Prop} {s t u : Ant3} (h1 : Equiv R s t) (h2 : Equiv R t u) :
    Equiv R s u :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    fun c hc => (h1.2.2.2.2 c hc).trans (h2.2.2.2.2 c hc)⟩

theorem Equiv.mono {R R' : V → Prop} {s t : Ant3} (h : Equiv R s t) (hR : ∀ c, R' c → R c) :
    Equiv R' s t := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun c hc => h.2.2.2.2 c (hR c hc)⟩

/-- A finite check for agreement. -/
theorem agree_of_filter {R : V → Prop} [DecidablePred R] {s t : Ant3}
    (h1 : s.b1.filter R = t.b1.filter R) (h2 : s.b2.filter R = t.b2.filter R)
    (h3 : s.b3.filter R = t.b3.filter R) : Agree R s t := by
  intro c hc
  have e1 := congrArg (c ∈ ·) h1
  have e2 := congrArg (c ∈ ·) h2
  have e3 := congrArg (c ∈ ·) h3
  simp only [Finset.mem_filter, hc, and_true, eq_iff_iff] at e1 e2 e3
  simp only [colour, colourOf, e1, e2, e3]

/-! ## The highway lemma -/

/-- The region `A` translated by `q`. -/
def reg (A : V → Prop) (q : V) : V → Prop := fun c => A (c - q)

structure HighwayData (A : V → Prop) (H0 : Ant3) (P : ℕ) (v : V) : Prop where
  forward : ∀ c, A c → A (c + v)
  p0 : H0.p = 0
  traj : ∀ j < P, A (run3 H0 j).p
  pP : (run3 H0 P).p = v
  frP : (run3 H0 P).fr = H0.fr ∧ (run3 H0 P).rt = H0.rt ∧ (run3 H0 P).up = H0.up
  agree : Agree (fun c => A (c - v)) (run3 H0 P) (shift v H0)

variable {A : V → Prop} {H0 : Ant3} {P : ℕ} {v : V}

theorem shift_traj (hd : HighwayData A H0 P v) (q : V) :
    ∀ i < P, reg A q (run3 (shift q H0) i).p := by
  intro i hi
  rw [run3_shift]
  simp only [reg, shift, add_sub_cancel_right]
  exact hd.traj i hi

theorem period (hd : HighwayData A H0 P v) {s : Ant3} {q : V}
    (h : Equiv (reg A q) s (shift q H0)) :
    Equiv (reg A (q + v)) (run3 s P) (shift (q + v) H0) := by
  obtain ⟨he, -⟩ := run3_equiv h P (shift_traj hd q)
  rw [run3_shift] at he
  obtain ⟨hp, hf, hr, hu, ha⟩ := he
  have hsub : ∀ c, reg A (q + v) c → reg A q c := by
    intro c hc
    have := hd.forward _ hc
    have e : c - (q + v) + v = c - q := by abel
    rwa [e] at this
  refine ⟨?_, ?_, ?_, ?_, fun c hc => ?_⟩
  · rw [hp]; simp only [shift, hd.pP, hd.p0, zero_add]; abel
  · rw [hf]; simp only [shift, hd.frP.1]
  · rw [hr]; simp only [shift, hd.frP.2.1]
  · rw [hu]; simp only [shift, hd.frP.2.2]
  · rw [ha c (hsub c hc), colour_shift, colour_shift]
    have := hd.agree (c - q) (by simpa [reg, sub_sub] using hc)
    rw [this, colour_shift, sub_sub]

/-- **Highway lemma (3D).** -/
theorem highway3 (hd : HighwayData A H0 P v) (S : ℕ → Ant3) (hS : ∀ n, S (n + 1) = step3 (S n))
    (T : ℕ) (q : V) (h0 : Equiv (reg A q) (S T) (shift q H0)) (hP : 0 < P) :
    ∀ n, T ≤ n →
      ((S (n + P)).b1.card : ℤ) = (S n).b1.card + ((run3 H0 P).b1.card - H0.b1.card) ∧
        (S (n + P)).p = (S n).p + v := by
  have hrun : ∀ n m, S (n + m) = run3 (S n) m := by
    intro n m
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, hS, ih, run3_succ]
  have hper : ∀ k : ℕ, Equiv (reg A (q + (k : ℤ) • v)) (S (T + P * k))
      (shift (q + (k : ℤ) • v) H0) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have := period hd ih
      rw [← hrun] at this
      have e1 : q + (((k + 1 : ℕ) : ℤ)) • v = q + (k : ℤ) • v + v := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      have e2 : T + P * (k + 1) = T + P * k + P := by ring
      rw [e1, e2]; exact this
  have inside : ∀ k j, j ≤ P →
      ((S (T + P * k + j)).b1.card : ℤ) - (S (T + P * k)).b1.card =
          (run3 H0 j).b1.card - H0.b1.card ∧
        (S (T + P * k + j)).p = q + (k : ℤ) • v + (run3 H0 j).p := by
    intro k j hj
    obtain ⟨he, hc⟩ := run3_equiv (hper k) j (fun i hi => shift_traj hd _ i (by omega))
    rw [run3_shift, card_shift, card_shift] at hc
    rw [run3_shift] at he
    rw [hrun]
    refine ⟨hc, ?_⟩
    rw [he.1]; simp only [shift]; abel
  intro n hn
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < P ∧ n = T + P * k + j :=
    ⟨(n - T) / P, (n - T) % P, Nat.mod_lt _ hP, by
      have := Nat.div_add_mod (n - T) P; omega⟩
  have e1 := inside k j hj.le
  have e2 := inside (k + 1) j hj.le
  have e3 := inside k P le_rfl
  have hidx : T + P * k + j + P = T + P * (k + 1) + j := by ring
  have hidx' : T + P * k + P = T + P * (k + 1) := by ring
  rw [hidx]
  rw [hidx'] at e3
  refine ⟨by linarith [e1.1, e2.1, e3.1], ?_⟩
  rw [e2.2, e1.2]; push_cast; rw [add_smul, one_smul]; abel

/-- Executable trajectory check. -/
def trajOK (A : V → Bool) : ℕ → Ant3 → Bool
  | 0, _ => true
  | n + 1, s => A s.p && trajOK A n (step3 s)

theorem trajOK_spec (A : V → Bool) :
    ∀ n (s : Ant3), trajOK A n s = true → ∀ j < n, A (run3 s j).p = true := by
  intro n
  induction n with
  | zero => intro s _ j hj; omega
  | succ n ih =>
    intro s h j hj
    simp only [trajOK, Bool.and_eq_true] at h
    rcases j with _ | j
    · exact h.1
    · rw [run3_succ']
      exact ih _ h.2 j (by omega)

end Langton3
