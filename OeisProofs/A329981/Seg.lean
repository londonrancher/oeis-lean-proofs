import OeisProofs.A329981.Defs
import OeisProofs.A329981.Arith

/-!
# OEIS A329981: the segment induction

Segment `s ≥ 3` starts at time `T (s - 3)` with value `0` and visit counts `C s`.
It consists of the zero, an optional degenerate block (`s % 3 = 2`: four copies of `m = s / 3`),
blocks `j = j0 s, …, J s - 1` of the form `(A, B) × 3` with `A = m + j`,
`B = s - 2 - 2 m - 2 j`, and the final value `m + J s`.
-/

namespace OeisA329981

set_option linter.unusedSimpArgs false

/-- One step, with the counts given by a function. -/
theorem adv {t x : ℕ} {F : ℕ → ℕ} (hp : pos t = x) (hd : ∀ v, dep t v = F v) :
    pos (t + 1) = (F x + 1) / 3 ∧ ∀ v, dep (t + 1) v = F v + if x = v then 1 else 0 := by
  refine ⟨?_, fun v => ?_⟩
  · rw [pos_succ, hp, hd]
  · rw [dep_succ, hp, hd]

/-- A block `(A, B) × 3`, followed by `A + 1`. -/
theorem block {t A B : ℕ} {F : ℕ → ℕ} (hAB : A ≠ B) (hp : pos t = A)
    (hd : ∀ v, dep t v = F v) (hA : F A + 1 = 3 * B) (hB : F B = 3 * A) :
    (∀ r, r < 6 → pos (t + r) = if r % 2 = 0 then A else B) ∧ pos (t + 6) = A + 1 ∧
      ∀ v, dep (t + 6) v = F v + (if A = v then 3 else 0) + (if B = v then 3 else 0) := by
  have hBA : B ≠ A := fun h => hAB h.symm
  obtain ⟨p1, d1⟩ := adv hp hd
  have q1 : pos (t + 1) = B := by rw [p1]; omega
  obtain ⟨p2, d2⟩ := adv q1 d1
  have q2 : pos (t + 1 + 1) = A := by
    rw [p2]; simp only [hAB, hBA, ite_true, ite_false]; omega
  obtain ⟨p3, d3⟩ := adv q2 d2
  have q3 : pos (t + 1 + 1 + 1) = B := by
    rw [p3]; simp only [hAB, hBA, ite_true, ite_false]; omega
  obtain ⟨p4, d4⟩ := adv q3 d3
  have q4 : pos (t + 1 + 1 + 1 + 1) = A := by
    rw [p4]; simp only [hAB, hBA, ite_true, ite_false]; omega
  obtain ⟨p5, d5⟩ := adv q4 d4
  have q5 : pos (t + 1 + 1 + 1 + 1 + 1) = B := by
    rw [p5]; simp only [hAB, hBA, ite_true, ite_false]; omega
  obtain ⟨p6, d6⟩ := adv q5 d5
  refine ⟨fun r hr => ?_, ?_, fun v => ?_⟩
  · interval_cases r
    · simpa using hp
    · simpa using q1
    · simpa using q2
    · simpa using q3
    · simpa using q4
    · simpa using q5
  · rw [p6]; simp only [hAB, hBA, ite_true, ite_false]; omega
  · rw [d6]; split_ifs <;> omega

/-- Start times of the segments: segment `k + 3` starts at time `T k`. -/
def T : ℕ → ℕ
  | 0 => 2
  | k + 1 => T k + L (k + 3)

/-- The invariant at the start of segment `s`, at time `t`. -/
def Inv (s t : ℕ) : Prop := pos t = 0 ∧ ∀ v, dep t v = C s v

/-- The invariant when block `j` of segment `s` (started at time `t`) begins. -/
def BI (s t j : ℕ) : Prop := pos (t + 1 + 6 * j - 2 * j0 s) = s / 3 + j ∧
  ∀ v, dep (t + 1 + 6 * j - 2 * j0 s) v = E s j v

theorem seg_first (s t : ℕ) (hs : 3 ≤ s) (h : Inv s t) :
    pos (t + 1) = s / 3 ∧ ∀ v, dep (t + 1) v = C s v + if 0 = v then 1 else 0 := by
  obtain ⟨p1, d1⟩ := adv h.1 h.2
  exact ⟨by rw [p1, C_zero s hs], d1⟩

theorem BI_first (s t : ℕ) (hs : 3 ≤ s) (h : Inv s t) : BI s t (j0 s) := by
  obtain ⟨p1, d1⟩ := seg_first s t hs h
  by_cases hP : s % 3 = 2
  · have hj : j0 s = 1 := by unfold j0; simp [hP]
    have hm : s / 3 ≠ 0 := by omega
    have hCm := C_P s hs hP
    obtain ⟨p2, d2⟩ := adv p1 d1
    have q2 : pos (t + 1 + 1) = s / 3 := by rw [p2, hCm]; simp only [Ne.symm hm, ite_true, ite_false]; omega
    obtain ⟨p3, d3⟩ := adv q2 d2
    have q3 : pos (t + 1 + 1 + 1) = s / 3 := by
      rw [p3, hCm]; simp only [Ne.symm hm, ite_true, ite_false]; omega
    obtain ⟨p4, d4⟩ := adv q3 d3
    have q4 : pos (t + 1 + 1 + 1 + 1) = s / 3 := by
      rw [p4, hCm]; simp only [Ne.symm hm, ite_true, ite_false]; omega
    obtain ⟨p5, d5⟩ := adv q4 d4
    rw [hj]
    refine ⟨?_, fun v => ?_⟩
    · rw [show t + 1 + 6 * 1 - 2 * j0 s = t + 1 + 1 + 1 + 1 + 1 by omega]
      rw [p5, hCm]; simp only [Ne.symm hm, ite_true, ite_false]; omega
    · rw [show t + 1 + 6 * 1 - 2 * j0 s = t + 1 + 1 + 1 + 1 + 1 by omega]
      rw [d5, E_init_P s v hP]; split_ifs <;> omega
  · have hj : j0 s = 0 := by unfold j0; simp [hP]
    rw [hj]
    refine ⟨?_, fun v => ?_⟩
    · rw [show t + 1 + 6 * 0 - 2 * j0 s = t + 1 by omega, p1]; rfl
    · rw [show t + 1 + 6 * 0 - 2 * j0 s = t + 1 by omega, d1, E_init s v hj]

theorem BI_step (s t j : ℕ) (hs : 3 ≤ s) (hj0 : j0 s ≤ j) (hj : j < J s) (h : BI s t j) :
    (∀ r, r < 6 → pos (t + 1 + 6 * j - 2 * j0 s + r) =
      if r % 2 = 0 then s / 3 + j else s - 2 - 2 * (s / 3) - 2 * j) ∧ BI s t (j + 1) := by
  obtain ⟨hB1, hB2⟩ := B_pos s j hs hj0 hj
  obtain ⟨b1, b2, b3⟩ := block (by omega) h.1 h.2 (E_A s j hs hj0 hj) (E_B s j hs hj0 hj)
  have ht : t + 1 + 6 * (j + 1) - 2 * j0 s = t + 1 + 6 * j - 2 * j0 s + 6 := by
    have : j0 s ≤ 1 := by unfold j0; split_ifs <;> omega
    omega
  refine ⟨b1, ?_, fun v => ?_⟩
  · rw [ht, b2]; omega
  · rw [ht, b3, E_succ s j v hs hj0 hj]

theorem BI_all (s t : ℕ) (hs : 3 ≤ s) (h : Inv s t) :
    ∀ j, j0 s ≤ j → j ≤ J s → BI s t j := by
  intro j
  induction j with
  | zero => intro h0 _; rw [show 0 = j0 s by omega]; exact BI_first s t hs h
  | succ j ih =>
    intro h0 hj
    by_cases hjj : j0 s ≤ j
    · exact (BI_step s t j hs hjj (by omega) (ih hjj (by omega))).2
    · rw [show j + 1 = j0 s by omega]; exact BI_first s t hs h

theorem Inv_next (s t : ℕ) (hs : 3 ≤ s) (h : Inv s t) : Inv (s + 1) (t + L s) := by
  have hb := BI_all s t hs h (J s) (j0_le_J s hs) le_rfl
  obtain ⟨p1, d1⟩ := adv hb.1 hb.2
  have ht : t + 1 + 6 * J s - 2 * j0 s + 1 = t + L s := by
    have := j0_le_J s hs
    unfold L; omega
  rw [← ht]
  refine ⟨?_, fun v => ?_⟩
  · rw [p1]; have := E_end s hs; omega
  · rw [d1, C_next s v hs]

theorem Inv_base : Inv 3 2 := by
  refine ⟨rfl, fun v => ?_⟩
  show ([0, 0] : List ℕ).count v = C 3 v
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  unfold C
  split_ifs <;> omega

theorem Inv_T (k : ℕ) : Inv (k + 3) (T k) := by
  induction k with
  | zero => exact Inv_base
  | succ k ih => exact Inv_next (k + 3) (T k) (by omega) ih

/-- Closed form of the value at offset `i` of segment `s`. -/
def segVal (s i : ℕ) : ℕ :=
  if i = 0 then 0
  else if j0 s = 1 ∧ i ≤ 4 then s / 3
  else if (i - 1 + 2 * j0 s) % 6 % 2 = 0 then s / 3 + (i - 1 + 2 * j0 s) / 6
  else s - 2 - 2 * (s / 3) - 2 * ((i - 1 + 2 * j0 s) / 6)

theorem segVal_block (s j r : ℕ) (hj0 : j0 s ≤ j) (hr : r < 6) :
    segVal s (1 + 6 * j - 2 * j0 s + r) =
      if r % 2 = 0 then s / 3 + j else s - 2 - 2 * (s / 3) - 2 * j := by
  unfold segVal j0 at *
  split_ifs at * <;> fin_arith

theorem pos_seg (s t : ℕ) (hs : 3 ≤ s) (h : Inv s t) (i : ℕ) (hi : i < L s) :
    pos (t + i) = segVal s i := by
  have hjJ := j0_le_J s hs
  have hj01 : j0 s ≤ 1 := by unfold j0; split_ifs <;> omega
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; unfold segVal; simpa using h.1
  by_cases hdeg : j0 s = 1 ∧ i ≤ 4
  · -- the degenerate block: four copies of `s / 3`
    have hP : s % 3 = 2 := by by_contra hc; simp [j0, hc] at hdeg
    have hval : segVal s i = s / 3 := by unfold segVal; rw [ite_eq_right (by omega), ite_eq_left hdeg]
    rw [hval]
    obtain ⟨p1, d1⟩ := seg_first s t hs h
    have hm : s / 3 ≠ 0 := by omega
    have hCm := C_P s hs hP
    obtain ⟨p2, d2⟩ := adv p1 d1
    have q2 : pos (t + 1 + 1) = s / 3 := by rw [p2, hCm]; simp only [Ne.symm hm, ite_true, ite_false]; omega
    obtain ⟨p3, d3⟩ := adv q2 d2
    have q3 : pos (t + 1 + 1 + 1) = s / 3 := by
      rw [p3, hCm]; simp only [Ne.symm hm, ite_true, ite_false]; omega
    obtain ⟨p4, d4⟩ := adv q3 d3
    have q4 : pos (t + 1 + 1 + 1 + 1) = s / 3 := by
      rw [p4, hCm]; simp only [Ne.symm hm, ite_true, ite_false]; omega
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact p1
    · exact q2
    · exact q3
    · exact q4
  · set k := i - 1 + 2 * j0 s with hk
    have hk6 : k / 6 ≤ J s := by unfold L at hi; omega
    have hkj0 : j0 s ≤ k / 6 := by omega
    rcases Nat.lt_or_ge (k / 6) (J s) with hlt | hge
    · -- inside a block
      have hb := BI_all s t hs h (k / 6) hkj0 hlt.le
      have hv := (BI_step s t (k / 6) hs hkj0 hlt hb).1 (k % 6) (Nat.mod_lt _ (by norm_num))
      have hi' : i = 1 + 6 * (k / 6) - 2 * j0 s + k % 6 := by omega
      rw [hi', segVal_block s (k / 6) (k % 6) hkj0 (Nat.mod_lt _ (by norm_num)), ← hv]
      congr 1
      omega
    · -- the final value
      have hkJ : k / 6 = J s := by omega
      have hb := BI_all s t hs h (J s) hjJ le_rfl
      have hi' : i = 1 + 6 * J s - 2 * j0 s := by unfold L at hi; omega
      have hval : segVal s i = s / 3 + J s := by
        rw [hi']
        have := segVal_block s (J s) 0 hjJ (by norm_num)
        simpa using this
      rw [hval, ← hb.1, hi']
      congr 1
      omega

end OeisA329981
