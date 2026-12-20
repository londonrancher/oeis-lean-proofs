import OeisProofs.Torus8.Seq

/-!
# The 8 × 8 toroidal pattern `P12` (Karttunen): exact period 132, mirror symmetry after 66

Cells are (row, column), 0-indexed from the top-left, as in the EXAMPLE of the OEIS entry.
-/

namespace Torus8

def P12L : List TC := [(2, 1), (2, 2), (3, 1), (3, 3), (4, 2), (4, 3), (5, 2), (5, 3)]
def P12 : Finset TC := P12L.toFinset
def BP12 : ℕ := encT P12L

theorem repP12 : Rep P12 BP12 := rep_encT _

/-- Checks `q = 1, …, k` in one pass: `brun B0 q ≠ B0`. -/
def allNeP12 (B0 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, B => B != B0 && allNeP12 B0 k (bstep B)

theorem allNeP12_spec (B0 : ℕ) : ∀ k B, allNeP12 B0 k B = true → ∀ i, i < k → brun B i ≠ B0 := by
  intro k
  induction k with
  | zero => intro B _ i hi; omega
  | succ k ih =>
    intro B h i hi
    simp only [allNeP12, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases i with _ | i
    · exact h.1
    · rw [← brun_bstep]; exact ih _ h.2 i (by omega)

theorem chkP12 : brun BP12 132 = BP12 ∧ allNeP12 BP12 131 (bstep BP12) = true ∧
    (List.range 66).all (fun n => brun BP12 (66 + n) == encT ((cellsOf (brun BP12 n)).map (mirrorCell 7))) = true := by
  decide +kernel

/-- The configuration has exact period 132. -/
theorem periodP12 : trun P12 132 = P12 := by
  have := rep_brun repP12 132
  rw [chkP12.1] at this
  exact rep_unique this repP12

theorem leastP12 : ∀ q, 0 < q → q < 132 → trun P12 q ≠ P12 := by
  intro q h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by omega⟩
  have hne := allNeP12_spec BP12 131 _ chkP12.2.1 i (by omega)
  have e : brun (bstep BP12) i = brun BP12 (i + 1) := brun_bstep _ i
  exact rep_ne (rep_brun repP12 (i + 1)) repP12 (by rw [← e]; exact hne)

/-- Generations `66, …, 131` are generations `0, …, 65` reflected (`c ↦ 7 - c`). -/
theorem mirrorP12 : ∀ n, n < 66 → trun P12 (66 + n) = mirror 7 (trun P12 n) := by
  intro n hn
  have h := List.all_eq_true.mp chkP12.2.2 n (List.mem_range.mpr hn)
  rw [beq_iff_eq] at h
  have r1 := rep_brun repP12 (66 + n)
  rw [h] at r1
  exact rep_unique r1 (mirror_rep (rep_brun repP12 n) 7)

end Torus8
