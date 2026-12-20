import OeisProofs.A325953.Main

/-!
# A325954 and A325955: blue and yellow cells of the 3D Langton's ant

OEIS A325954 ("Langton's ant on a three-dimensional grid: number of blue cells on the grid after
n moves of the ant"), FORMULA (Jinyuan Wang): "a(n) = a(n-28) + 2 for n >= 93504".
OEIS A325955 (yellow cells), FORMULA: "a(n) = a(n-28) + 4 for n >= 93504".

Same ant as A325953 (`OeisProofs/A325953`, Charlie Neder's conventions): colours 0 white, 1 black,
2 blue, 3 yellow, kept in the sets `b1, b2, b3`.

Proof: (1) the three sets stay pairwise disjoint, so a move changes `#b2` by `+1` on a black
cell, `-1` on a blue cell, `0` otherwise, and `#b3` by `+1` on blue, `-1` on yellow;
(2) the colour `cr m` read by the ant at time `m` satisfies `cr (m + 28) = cr m` for all
`m ≥ 93476` (kernel lockstep on `[93476, 94161]` from the certified checkpoint at 93475, then
the highway of `OeisProofs/A325953`); (3) over the 28 moves from time 93476 the blue count grows by 2
and the yellow count by 4 (kernel), so `a(m + 28) - a(m)` is constant from 93476 on.
Both thresholds are sharp (`… _sharp`): from time 93475 the counts grow by 4 and 3.
-/

namespace OeisA325953

open Langton3

/-! ## Disjointness and the counts -/

def Disj (s : Ant3) : Prop := Disjoint s.b1 s.b2 ∧ Disjoint s.b1 s.b3 ∧ Disjoint s.b2 s.b3

theorem recol0 (p : V) (b1 b2 b3 : Finset V) : recol 0 p b1 b2 b3 = (insert p b1, b2, b3) := rfl
theorem recol1 (p : V) (b1 b2 b3 : Finset V) :
    recol 1 p b1 b2 b3 = (b1.erase p, insert p b2, b3) := rfl
theorem recol2 (p : V) (b1 b2 b3 : Finset V) :
    recol 2 p b1 b2 b3 = (b1, b2.erase p, insert p b3) := rfl
theorem recol3 (p : V) (b1 b2 b3 : Finset V) : recol 3 p b1 b2 b3 = (b1, b2, b3.erase p) := rfl

theorem disj_step {s : Ant3} (h : Disj s) : Disj (step3 s) := by
  obtain ⟨h12, h13, h23⟩ := h
  rw [Finset.disjoint_left] at h12 h13 h23
  unfold Disj step3
  simp only [Finset.disjoint_left]
  unfold colour colourOf
  by_cases p1 : s.p ∈ s.b1
  · have p2 : s.p ∉ s.b2 := h12 p1
    have p3 : s.p ∉ s.b3 := h13 p1
    simp only [p1, ↓reduceIte]
    simp only [recol, one_ne_zero, ↓reduceIte, Finset.mem_erase, Finset.mem_insert]
    refine ⟨?_, ?_, ?_⟩
    · rintro a ⟨ha, ha1⟩ (rfl | ha2)
      · exact ha rfl
      · exact h12 ha1 ha2
    · rintro a ⟨-, ha1⟩ ha3; exact h13 ha1 ha3
    · rintro a (rfl | ha2) ha3
      · exact p3 ha3
      · exact h23 ha2 ha3
  by_cases p2 : s.p ∈ s.b2
  · have p3 : s.p ∉ s.b3 := h23 p2
    simp only [p1, p2, ↓reduceIte, recol2, Finset.mem_erase, Finset.mem_insert]
    refine ⟨?_, ?_, ?_⟩
    · rintro a ha1 ⟨-, ha2⟩; exact h12 ha1 ha2
    · rintro a ha1 (rfl | ha3)
      · exact p1 ha1
      · exact h13 ha1 ha3
    · rintro a ⟨ha, ha2⟩ (rfl | ha3)
      · exact ha rfl
      · exact h23 ha2 ha3
  by_cases p3 : s.p ∈ s.b3
  · simp only [p1, p2, p3, ↓reduceIte, recol3, Finset.mem_erase]
    exact ⟨fun a ha1 ha2 => h12 ha1 ha2, fun a ha1 ha3 => h13 ha1 ha3.2,
      fun a ha2 ha3 => h23 ha2 ha3.2⟩
  · simp only [p1, p2, p3, ↓reduceIte]
    simp only [recol, ↓reduceIte, Finset.mem_insert]
    refine ⟨?_, ?_, ?_⟩
    · rintro a (rfl | ha1) ha2
      · exact p2 ha2
      · exact h12 ha1 ha2
    · rintro a (rfl | ha1) ha3
      · exact p3 ha3
      · exact h13 ha1 ha3
    · exact fun a ha2 ha3 => h23 ha2 ha3

def db (k : ℕ) : ℤ := if k = 1 then 1 else if k = 2 then -1 else 0
def dy (k : ℕ) : ℤ := if k = 2 then 1 else if k = 3 then -1 else 0

theorem card_b2_step {s : Ant3} (h : Disj s) :
    ((step3 s).b2.card : ℤ) = s.b2.card + db (colour s s.p) := by
  obtain ⟨h12, h13, h23⟩ := h
  rw [Finset.disjoint_left] at h12 h13 h23
  show (((recol (colour s s.p) s.p s.b1 s.b2 s.b3).2.1.card : ℕ) : ℤ) = _
  unfold db colour colourOf
  by_cases p1 : s.p ∈ s.b1
  · simp only [p1, ↓reduceIte]
    simp only [recol, one_ne_zero, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (h12 p1)]; push_cast; ring
  by_cases p2 : s.p ∈ s.b2
  · simp only [p1, p2, ↓reduceIte]
    rw [recol2]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    rw [Finset.card_erase_of_mem p2]
    have : 0 < s.b2.card := Finset.card_pos.mpr ⟨_, p2⟩
    push_cast [Nat.cast_sub (by omega : 1 ≤ s.b2.card)]; norm_num; ring
  by_cases p3 : s.p ∈ s.b3
  · simp [p1, p2, p3, recol]
  · simp [p1, p2, p3, recol]

theorem card_b3_step {s : Ant3} (h : Disj s) :
    ((step3 s).b3.card : ℤ) = s.b3.card + dy (colour s s.p) := by
  obtain ⟨h12, h13, h23⟩ := h
  rw [Finset.disjoint_left] at h12 h13 h23
  show (((recol (colour s s.p) s.p s.b1 s.b2 s.b3).2.2.card : ℕ) : ℤ) = _
  unfold dy colour colourOf
  by_cases p1 : s.p ∈ s.b1
  · simp [p1, recol]
  by_cases p2 : s.p ∈ s.b2
  · simp only [p1, p2, ↓reduceIte, recol2]
    rw [Finset.card_insert_of_notMem (h23 p2)]; push_cast; ring
  by_cases p3 : s.p ∈ s.b3
  · simp only [p1, p2, p3, ↓reduceIte, recol3]
    rw [Finset.card_erase_of_mem p3]
    have : 0 < s.b3.card := Finset.card_pos.mpr ⟨_, p3⟩
    push_cast [Nat.cast_sub (by omega : 1 ≤ s.b3.card)]; ring
  · simp [p1, p2, p3, recol]

theorem disj_S (n : ℕ) : Disj (S n) := by
  induction n with
  | zero => simp [Disj, S, run3, start]
  | succ n ih => rw [S_succ]; exact disj_step ih

/-- **A325954**: blue cells after `n` moves. -/
def a325954 (n : ℕ) : ℕ := (run3 start n).b2.card
/-- **A325955**: yellow cells after `n` moves. -/
def a325955 (n : ℕ) : ℕ := (run3 start n).b3.card

/-- The colour read at time `m`. -/
def cr (m : ℕ) : ℕ := colour (S m) (S m).p

theorem blue_succ (m : ℕ) : (a325954 (m + 1) : ℤ) = a325954 m + db (cr m) := by
  show ((S (m + 1)).b2.card : ℤ) = (S m).b2.card + _
  rw [S_succ, card_b2_step (disj_S m)]; rfl

theorem yellow_succ (m : ℕ) : (a325955 (m + 1) : ℤ) = a325955 m + dy (cr m) := by
  show ((S (m + 1)).b3.card : ℤ) = (S m).b3.card + _
  rw [S_succ, card_b3_step (disj_S m)]; rfl

theorem blue_sum (m n : ℕ) : (a325954 (m + n) : ℤ) = a325954 m +
    ∑ j ∈ Finset.range n, db (cr (m + j)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, blue_succ, ih, Finset.sum_range_succ]; ring

theorem yellow_sum (m n : ℕ) : (a325955 (m + n) : ℤ) = a325955 m +
    ∑ j ∈ Finset.range n, dy (cr (m + j)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, yellow_succ, ih, Finset.sum_range_succ]; ring

set_option maxRecDepth 100000 in
theorem a325954_values : (List.range 86).map a325954 =
    [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 2, 2, 3, 4, 4, 3, 3, 3, 3, 3, 3, 3, 4,
      4, 4, 5, 5, 5, 5, 4, 4, 4, 5, 5, 5, 5, 4, 5, 6, 6, 7, 8, 8, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 9,
      9, 9, 9, 8, 9, 10, 9, 9, 10, 10, 10, 10, 9, 8, 8, 8, 7, 8, 8, 8, 8, 7, 8, 9] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem a325955_values : (List.range 87).map a325955 =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 5] := by
  decide +kernel

/-! ## Kernel computations from the checkpoint at time 93475 -/

/-- The colour under the ant in the fast model. -/
def kf (e : FS3) : ℕ := bval e.M1 e.M2 (B3.idx e.x e.y e.z)

theorem cr_of {m : ℕ} {e : FS3} (h : Rep3 B3 (S m) e) : cr m = kf e := by
  obtain ⟨hx, hy, hz, hp, -, -, -, -, -, -, -, hcol, -⟩ := h
  unfold cr kf; rw [hp]; exact hcol _ _ _ hx hy hz

/-- Sum of `w` of the colours read during `n` fast moves. -/
def dsum (w : ℕ → ℤ) : ℕ → FS3 → Option ℤ
  | 0, _ => some 0
  | n + 1, e =>
    match fstep3 B3 e with
    | some e' => (dsum w n e').map (fun x => w (kf e) + x)
    | none => none

theorem dsum_spec (w : ℕ → ℤ) : ∀ n {m : ℕ} {e : FS3} {x : ℤ}, Rep3 B3 (S m) e →
    dsum w n e = some x → x = ∑ j ∈ Finset.range n, w (cr (m + j)) := by
  intro n
  induction n with
  | zero => intro m e x _ h; simp [dsum] at h; simp [h]
  | succ n ih =>
    intro m e x hr h
    rcases hs : fstep3 B3 e with _ | e'
    · simp [dsum, hs] at h
    rcases hd : dsum w n e' with _ | y
    · simp [dsum, hs, hd] at h
    simp only [dsum, hs, hd, Option.map_some, Option.some.injEq] at h
    have r' : Rep3 B3 (S (m + 1)) e' := by
      have := fstep3_rep hr hs; rwa [S_succ]
    have := ih r' hd
    rw [← h, this, Finset.sum_range_succ', ← cr_of hr]
    simp only [add_zero]
    rw [add_comm]; congr 1
    apply Finset.sum_congr rfl; intro j _; congr 2; ring

def okK (a b : FS3) : Bool := kf a == kf b

/-- From `E12` (time 93475): `e2` (93503), `f1` (93476), `f2` (93504). -/
def runK : Bool :=
  match go3 B3 28 E12 with
  | none => false
  | some e2 =>
    dsum db 28 E12 == some 4 && dsum dy 28 E12 == some 3 &&
    match go3 B3 1 E12, go3 B3 1 e2 with
    | some f1, some f2 => go3pair B3 okK 685 f1 f2 &&
        dsum db 28 f1 == some 2 && dsum dy 28 f1 == some 4
    | _, _ => false

theorem runK_eq : runK = true := by decide +kernel

theorem factsK :
    (∑ j ∈ Finset.range 28, db (cr (93475 + j))) = 4 ∧
    (∑ j ∈ Finset.range 28, dy (cr (93475 + j))) = 3 ∧
    (∑ j ∈ Finset.range 28, db (cr (93476 + j))) = 2 ∧
    (∑ j ∈ Finset.range 28, dy (cr (93476 + j))) = 4 ∧
    ∀ j ≤ 685, cr (93476 + j + 28) = cr (93476 + j) := by
  have h := runK_eq
  unfold runK at h
  rcases h2 : go3 B3 28 E12 with _ | e2
  · simp [h2] at h
  simp only [h2] at h
  rcases h3 : go3 B3 1 E12 with _ | f1
  · simp [h3] at h
  rcases h4 : go3 B3 1 e2 with _ | f2
  · simp [h3, h4] at h
  simp only [h3, h4, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hb0, hy0⟩, ⟨hg, hb1⟩, hy1⟩ := h
  have r1 : Rep3 B3 (S 93475) E12 := rep93475
  have r2 : Rep3 B3 (S 93503) e2 := by have := go3_rep 28 r1 h2; rwa [S_add] at this
  have r3 : Rep3 B3 (S 93476) f1 := by have := go3_rep 1 r1 h3; rwa [S_add] at this
  have r4 : Rep3 B3 (S 93504) f2 := by have := go3_rep 1 r2 h4; rwa [S_add] at this
  refine ⟨(dsum_spec db 28 r1 hb0).symm, (dsum_spec dy 28 r1 hy0).symm,
    (dsum_spec db 28 r3 hb1).symm, (dsum_spec dy 28 r3 hy1).symm, ?_⟩
  intro j hj
  obtain ⟨a, b, ra, rb, hab⟩ := go3pair_spec 685 hg r3 r4 j hj
  rw [S_add] at ra rb
  rw [show 93504 + j = 93476 + j + 28 by ring] at rb
  simp only [okK, beq_iff_eq] at hab
  rw [cr_of ra, cr_of rb, hab]

/-! ## The colour read on the highway -/

theorem periodsK : ∀ k : ℕ, Equiv (reg (fun c => AB c = true) ((25, 34, 18) + (k : ℤ) • (0, 1, 1)))
    (S (94161 + 28 * k)) (shift ((25, 34, 18) + (k : ℤ) • (0, 1, 1)) H0) := by
  intro k
  induction k with
  | zero => simpa using facts.2.2.2.2.2
  | succ k ih =>
    have := period hdata ih
    rw [S_add] at this
    have e1 : ((25, 34, 18) : V) + (((k + 1 : ℕ) : ℤ)) • (0, 1, 1) =
        (25, 34, 18) + (k : ℤ) • (0, 1, 1) + (0, 1, 1) := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [e1, show 94161 + 28 * (k + 1) = 94161 + 28 * k + 28 by ring]; exact this

theorem cr_phase (k j : ℕ) (hj : j < 28) : cr (94161 + 28 * k + j) = colour (run3 H0 j) (run3 H0 j).p := by
  obtain ⟨he, -⟩ := run3_equiv (periodsK k) j (fun i hi => shift_traj hdata _ i (by omega))
  have := (step3_equiv he (shift_traj hdata _ j hj)).2
  rw [S_add, run3_shift, colour_shift] at this
  unfold cr; rw [this]; simp [shift]

theorem cr_periodic (m : ℕ) (hm : 93476 ≤ m) : cr (m + 28) = cr m := by
  by_cases h : m ≤ 94161
  · obtain ⟨j, rfl⟩ : ∃ j, m = 93476 + j := ⟨m - 93476, by omega⟩
    exact factsK.2.2.2.2 j (by omega)
  · obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 28 ∧ m = 94161 + 28 * k + j :=
      ⟨(m - 94161) / 28, (m - 94161) % 28, Nat.mod_lt _ (by omega), by omega⟩
    rw [show 94161 + 28 * k + j + 28 = 94161 + 28 * (k + 1) + j by ring, cr_phase _ _ hj,
      cr_phase _ _ hj]

/-! ## The formulas -/

theorem blue_shift (m : ℕ) (hm : 93476 ≤ m) : (a325954 (m + 28) : ℤ) = a325954 m + 2 := by
  obtain ⟨i, rfl⟩ : ∃ i, m = 93476 + i := ⟨m - 93476, by omega⟩
  induction i with
  | zero => rw [blue_sum, factsK.2.2.1]
  | succ i ih =>
    have h1 := blue_succ (93476 + i)
    have h2 := blue_succ (93476 + i + 28)
    have hc := cr_periodic (93476 + i) (by omega)
    rw [show 93476 + (i + 1) = 93476 + i + 1 by ring,
      show 93476 + i + 1 + 28 = 93476 + i + 28 + 1 by ring, h1, h2, hc, ih (by omega)]
    ring

theorem yellow_shift (m : ℕ) (hm : 93476 ≤ m) : (a325955 (m + 28) : ℤ) = a325955 m + 4 := by
  obtain ⟨i, rfl⟩ : ∃ i, m = 93476 + i := ⟨m - 93476, by omega⟩
  induction i with
  | zero => rw [yellow_sum, factsK.2.2.2.1]
  | succ i ih =>
    have h1 := yellow_succ (93476 + i)
    have h2 := yellow_succ (93476 + i + 28)
    have hc := cr_periodic (93476 + i) (by omega)
    rw [show 93476 + (i + 1) = 93476 + i + 1 by ring,
      show 93476 + i + 1 + 28 = 93476 + i + 28 + 1 by ring, h1, h2, hc, ih (by omega)]
    ring

/-- **A325954**: `a(n) = a(n-28) + 2` for all `n ≥ 93504`. -/
theorem a325954_formula (n : ℕ) (hn : 93504 ≤ n) : a325954 n = a325954 (n - 28) + 2 := by
  have := blue_shift (n - 28) (by omega)
  rw [show n - 28 + 28 = n by omega] at this
  exact_mod_cast this

/-- It fails at `n = 93503 = 93475 + 28`: there `a(n) = a(n-28) + 4`. -/
theorem a325954_sharp : (a325954 (93475 + 28) : ℤ) = a325954 93475 + 4 ∧
    a325954 (93475 + 28) ≠ a325954 93475 + 2 := by
  have h := blue_sum 93475 28
  rw [factsK.1] at h
  refine ⟨h, fun h' => ?_⟩
  have h'' : (a325954 (93475 + 28) : ℤ) = a325954 93475 + 2 := by exact_mod_cast h'
  rw [h] at h''
  omega

/-- **A325955**: `a(n) = a(n-28) + 4` for all `n ≥ 93504`. -/
theorem a325955_formula (n : ℕ) (hn : 93504 ≤ n) : a325955 n = a325955 (n - 28) + 4 := by
  have := yellow_shift (n - 28) (by omega)
  rw [show n - 28 + 28 = n by omega] at this
  exact_mod_cast this

/-- It fails at `n = 93503 = 93475 + 28`: there `a(n) = a(n-28) + 3`. -/
theorem a325955_sharp : (a325955 (93475 + 28) : ℤ) = a325955 93475 + 3 ∧
    a325955 (93475 + 28) ≠ a325955 93475 + 4 := by
  have h := yellow_sum 93475 28
  rw [factsK.2.1] at h
  refine ⟨h, fun h' => ?_⟩
  have h'' : (a325955 (93475 + 28) : ℤ) = a325955 93475 + 4 := by exact_mod_cast h'
  rw [h] at h''
  omega

end OeisA325953
