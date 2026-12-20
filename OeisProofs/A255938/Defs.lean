import OeisProofs.Langton.Basic

/-!
# OEIS A255938 and A274369: Langton's ant, definitions

* A255938: "Langton's ant walk: number of black cells on the infinite grid after the ant moves
  n times." The ant starts on a completely white grid. Convention of the OEIS program
  (M. F. Hasler): direction `1` (east, our `d = 0`), on a white cell turn right (`dir *= -1j`),
  on a black cell turn left; flip; move.
* A274369: "Let the starting square of Langton's ant have coordinates (0, 0), with the ant looking
  in negative x-direction. a(n) is the x-coordinate of the ant after n moves." Convention of the
  OEIS program: steps `[(1,0), (0,1), (-1,0), (0,-1)]`, start index `2`, white: index `-1`,
  black: index `+1`.

Both are the classic ant `step 3` (white: `d ↦ d + 3 ≡ d - 1`, black: `d ↦ d + 1`).
-/

namespace OeisA255938

open Langton

/-- The empty grid, ant at the origin facing direction `d`. -/
def start (d : ℕ) : Ant := ⟨∅, 0, d⟩

/-- A255938: number of black cells after `n` moves (start facing east). -/
def a255938 (n : ℕ) : ℕ := (run 3 (start 0) n).blk.card

/-- A274369: x-coordinate after `n` moves (start facing west). -/
def a274369 (n : ℕ) : ℤ := (run 3 (start 2) n).p.1

/-! ## The half-turn symmetry -/

/-- Rotate a state by 180 degrees about the origin. -/
def rot (s : Ant) : Ant := ⟨s.blk.map (Equiv.neg (ℤ × ℤ)).toEmbedding, -s.p, (s.d + 2) % 4⟩

theorem dirVec_add_two (d : ℕ) : dirVec ((d + 2) % 4) = -dirVec d := by
  have h := Nat.mod_lt d (by norm_num : 0 < 4)
  have e : (d + 2) % 4 = (d % 4 + 2) % 4 := by omega
  unfold dirVec
  rw [e, Nat.mod_mod]
  interval_cases (d % 4) <;> simp

theorem mem_rot {c : ℤ × ℤ} {s : Ant} : c ∈ (rot s).blk ↔ -c ∈ s.blk := by
  simp only [rot, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.neg_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨-c, h, neg_neg c⟩

theorem step_rot (s : Ant) : step 3 (rot s) = rot (step 3 s) := by
  have hm : -s.p ∈ (rot s).blk ↔ s.p ∈ s.blk := by rw [mem_rot, neg_neg]
  have hd1 : ((s.d + 2) % 4 + (4 - 3)) % 4 = ((s.d + (4 - 3)) % 4 + 2) % 4 := by omega
  have hd2 : ((s.d + 2) % 4 + 3) % 4 = ((s.d + 3) % 4 + 2) % 4 := by omega
  unfold step
  by_cases h : s.p ∈ s.blk
  · have h' : (rot s).p ∈ (rot s).blk := hm.mpr h
    simp only [h, h', ↓reduceIte]
    simp only [rot, Ant.mk.injEq]
    refine ⟨?_, ?_, hd1⟩
    · ext c; simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding,
        Equiv.neg_apply]
      constructor
      · rintro ⟨hne, a, ha, rfl⟩; exact ⟨a, ⟨fun h' => hne (by rw [h']), ha⟩, rfl⟩
      · rintro ⟨a, ⟨hne, ha⟩, rfl⟩; exact ⟨fun h' => hne (neg_injective h'), a, ha, rfl⟩
    · rw [hd1, dirVec_add_two]; abel
  · have h' : (rot s).p ∉ (rot s).blk := fun h'' => h (hm.mp h'')
    simp only [h, h', ↓reduceIte]
    simp only [rot, Ant.mk.injEq]
    refine ⟨?_, ?_, hd2⟩
    · ext c; simp only [Finset.mem_insert, Finset.mem_map, Equiv.coe_toEmbedding,
        Equiv.neg_apply]
      constructor
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact ⟨s.p, Or.inl rfl, rfl⟩
        · exact ⟨a, Or.inr ha, rfl⟩
      · rintro ⟨a, (rfl | ha), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, ha, rfl⟩
    · rw [hd2, dirVec_add_two]; abel

theorem run_rot (s : Ant) (n : ℕ) : run 3 (rot s) n = rot (run 3 s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, run_succ, ih, step_rot]

theorem rot_start : rot (start 2) = start 0 := by
  simp [rot, start]

/-- The black-cell count does not depend on the start direction east or west. -/
theorem a255938_eq (n : ℕ) : a255938 n = (run 3 (start 2) n).blk.card := by
  rw [a255938, ← rot_start, run_rot]
  simp [rot]

/-! ## The first terms -/

set_option maxRecDepth 100000 in
/-- The DATA of A255938 as shown on the OEIS page (`a(0..71)`). -/
theorem a255938_values : (List.range 72).map a255938 =
    [0, 1, 2, 3, 4, 3, 4, 5, 6, 7, 6, 7, 8, 9, 10, 9, 8, 7, 6, 7, 6, 7, 8, 9, 10, 9, 10, 11, 12,
      13, 12, 11, 10, 9, 10, 9, 10, 11, 12, 13, 12, 13, 14, 15, 16, 15, 14, 13, 12, 13, 12, 11,
      12, 13, 12, 13, 14, 15, 16, 15, 14, 13, 12, 13, 12, 13, 14, 15, 16, 15, 16, 17] := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The DATA of A274369 as shown on the OEIS page (`a(0..78)`). -/
theorem a274369_values : (List.range 79).map a274369 =
    [0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 2, 2, 1, 1, 2, 2, 3, 3, 2, 2,
      1, 1, 2, 2, 3, 3, 4, 4, 3, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2, 2, 1, 1, 0, 0, -1, -1, 0, 0, -1,
      -1, 0, 0, -1, -1, -2, -2, -1, -1, -2, -2, -3, -3, -2, -2, -1, -1, -2, -2, -3] := by
  decide +kernel

end OeisA255938
