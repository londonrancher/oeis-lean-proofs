import OeisProofs.Torus8.Seq

/-!
# The 8 × 8 toroidal pattern `P9` (Karttunen): exact period 48, mirror symmetry after 24

Cells are (row, column), 0-indexed from the top-left, as in the EXAMPLE of the OEIS entry.
-/

namespace Torus8

def P9L : List TC := [(2, 2), (3, 1), (3, 4), (4, 2), (4, 5), (5, 4)]
def P9 : Finset TC := P9L.toFinset
def BP9 : ℕ := encT P9L

theorem repP9 : Rep P9 BP9 := rep_encT _

/-- Checks `q = 1, …, k` in one pass: `brun B0 q ≠ B0`. -/
def allNe (B0 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, B => B != B0 && allNe B0 k (bstep B)

theorem allNe_spec (B0 : ℕ) : ∀ k B, allNe B0 k B = true → ∀ i, i < k → brun B i ≠ B0 := by
  intro k
  induction k with
  | zero => intro B _ i hi; omega
  | succ k ih =>
    intro B h i hi
    simp only [allNe, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases i with _ | i
    · exact h.1
    · rw [← brun_bstep]; exact ih _ h.2 i (by omega)

theorem chkP9 : brun BP9 48 = BP9 ∧ allNe BP9 47 (bstep BP9) = true ∧
    (List.range 24).all (fun n => brun BP9 (24 + n) == encT ((cellsOf (brun BP9 n)).map (mirrorCell 6))) = true := by
  decide +kernel

/-- The configuration has exact period 48. -/
theorem periodP9 : trun P9 48 = P9 := by
  have := rep_brun repP9 48
  rw [chkP9.1] at this
  exact rep_unique this repP9

theorem leastP9 : ∀ q, 0 < q → q < 48 → trun P9 q ≠ P9 := by
  intro q h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by omega⟩
  have hne := allNe_spec BP9 47 _ chkP9.2.1 i (by omega)
  have e : brun (bstep BP9) i = brun BP9 (i + 1) := brun_bstep _ i
  exact rep_ne (rep_brun repP9 (i + 1)) repP9 (by rw [← e]; exact hne)

/-- Generations `24, …, 47` are generations `0, …, 23` reflected (`c ↦ 6 - c`). -/
theorem mirrorP9 : ∀ n, n < 24 → trun P9 (24 + n) = mirror 6 (trun P9 n) := by
  intro n hn
  have h := List.all_eq_true.mp chkP9.2.2 n (List.mem_range.mpr hn)
  rw [beq_iff_eq] at h
  have r1 := rep_brun repP9 (24 + n)
  rw [h] at r1
  exact rep_unique r1 (mirror_rep (rep_brun repP9 n) 6)

end Torus8
