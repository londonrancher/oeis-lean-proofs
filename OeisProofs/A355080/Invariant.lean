import OeisProofs.A355080.Lists

/-!
# The row invariant

Write the working list at time `n` (after `n` passes) as `P ++ rest`, `|P| = n`
(`P` = the finished part of the sequence, `rest` = the unprocessed part).
"Row `r`" is the stretch of time after the original entry `r` has been processed and before the
original entry `r + 1` is processed.  The invariant `St N r n P A B` says that during row `r`

  `L N n = P ++ A ++ [r+1] ++ B ++ [r+2, r+3, …, N]`

where `A` (copies still to be processed in this row) and `B` (copies already pushed past the
original `r+1`) together hold `r` distinct values in `[1, r]`, every value has been processed at
most `r + 1` times, every value in `A` at most `r` times, and `1` sits in `A ∪ B` exactly once
(for `r ≥ 1`), with `count 1 P = r + count 1 B`.

Processing the head `x` of `A` (processed `c ≤ r` times before) re-inserts it `c` places
further on; since `|A| - 1 + 1 + |B| = r ≥ c`, it lands before the original `r + 2`, either
back in `A` (then `c + 1 ≤ r`) or in `B`.  When `x = 1` we have `c = r` and it lands in `B`, so
exactly one `1` is processed in each row.
-/

namespace OeisA355080

open List

/-- The row-`r` invariant at time `n`. -/
def St (N r n : ℕ) (P A B : List ℕ) : Prop :=
  L N n = P ++ (A ++ (r + 1) :: (B ++ List.range' (r + 2) (N - (r + 1)))) ∧
  r + 1 ≤ N ∧ P.length = n ∧ A.length + B.length = r ∧
  (∀ x ∈ P, 1 ≤ x ∧ x ≤ r) ∧ (∀ x ∈ A, 1 ≤ x ∧ x ≤ r ∧ P.count x ≤ r) ∧
  (∀ x ∈ B, 1 ≤ x ∧ x ≤ r) ∧ (∀ x, P.count x ≤ r + 1) ∧ (A ++ B).Nodup ∧
  A.count 1 + B.count 1 = min r 1 ∧ P.count 1 = r + B.count 1

theorem st_init (N : ℕ) (hN : 1 ≤ N) : St N 0 0 [] [] [] := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  refine ⟨?_, by omega, rfl, rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  rw [L_zero, List.range'_succ]
  simp

theorem count_append_single (P : List ℕ) (x y : ℕ) :
    (P ++ [x]).count y = P.count y + if x = y then 1 else 0 := by
  simp [List.count_append, List.count_singleton]

theorem count_cons' (B : List ℕ) (x y : ℕ) :
    (x :: B).count y = B.count y + if x = y then 1 else 0 := by
  simp [List.count_cons]

theorem st_stepA {N r n x : ℕ} {P A' B : List ℕ} (h : St N r n P (x :: A') B) :
    ∃ A₂ B₂, St N r (n + 1) (P ++ [x]) A₂ B₂ := by
  obtain ⟨hL, hN, hPl, hlen, hP, hA, hB, hcnt, hnd, h1, hP1⟩ := h
  obtain ⟨hx1, hxr, hc⟩ := hA x (by simp)
  have hnd' : x ∉ A' ++ B ∧ (A' ++ B).Nodup := by
    simpa [List.nodup_cons] using hnd
  have hxA' : x ∉ A' := fun hm => hnd'.1 (List.mem_append_left _ hm)
  have hxB : x ∉ B := fun hm => hnd'.1 (List.mem_append_right _ hm)
  have hlen' : A'.length + 1 + B.length = r := by simpa [Nat.add_right_comm] using hlen
  set c := P.count x with hcdef
  have hstep : L N (n + 1) = P ++ x :: (A' ++ (r + 1) ::
      (B ++ List.range' (r + 2) (N - (r + 1)))).insertIdx c x := by
    rw [L_succ, hL, ← hPl, List.cons_append]
    exact step_cons _ _ _
  -- counts of other values are unchanged
  have hcount_ne : ∀ y, y ≠ x → (P ++ [x]).count y = P.count y := by
    intro y hy; rw [count_append_single]; simp [Ne.symm hy]
  have hcount_x : (P ++ [x]).count x = c + 1 := by rw [count_append_single]; simp [hcdef]
  have hcnt' : ∀ y, (P ++ [x]).count y ≤ r + 1 := by
    intro y
    by_cases hy : y = x
    · subst hy; rw [hcount_x]; omega
    · rw [hcount_ne y hy]; exact hcnt y
  have hP' : ∀ y ∈ P ++ [x], 1 ≤ y ∧ y ≤ r := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hP y hy
    · simp at hy; subst hy; exact ⟨hx1, hxr⟩
  by_cases hcA : c ≤ A'.length
  · -- the copy stays in `A`
    have hpA : A'.insertIdx c x ~ x :: A' := List.perm_insertIdx x A' hcA
    refine ⟨A'.insertIdx c x, B, ?_, hN, by simp [hPl], ?_, hP', ?_, hB, hcnt', ?_, ?_, ?_⟩
    · rw [hstep, insertIdx_append_left _ _ _ _ hcA]; simp
    · rw [hpA.length_eq]; simpa using hlen
    · intro y hy
      rcases List.mem_cons.mp (hpA.mem_iff.mp hy) with hy | hy
      · subst hy; refine ⟨hx1, hxr, ?_⟩; rw [hcount_x]; omega
      · have hyx : y ≠ x := fun e => hxA' (e ▸ hy)
        obtain ⟨h1', h2', h3'⟩ := hA y (by simp [hy])
        exact ⟨h1', h2', by rw [hcount_ne y hyx]; exact h3'⟩
    · exact (hpA.append_right B).nodup_iff.mpr (by simpa using hnd)
    · rw [hpA.count_eq]; exact h1
    · -- `x ≠ 1`
      have hx1' : x ≠ 1 := by
        intro hx; subst hx
        have : (1 :: A').count 1 ≥ 1 := by simp
        have hB0 : B.count 1 = 0 := by have := Nat.min_le_right r 1; omega
        omega
      rw [count_append_single]; simp [hx1', hP1]
  · -- the copy is pushed past the original `r + 1`, into `B`
    set i := c - A'.length - 1 with hi
    have hiB : i ≤ B.length := by omega
    have hpB : B.insertIdx i x ~ x :: B := List.perm_insertIdx x B hiB
    refine ⟨A', B.insertIdx i x, ?_, hN, by simp [hPl], ?_, hP', ?_, ?_, hcnt', ?_, ?_, ?_⟩
    · rw [hstep, show c = A'.length + (i + 1) by omega, insertIdx_append_length,
        List.insertIdx_succ_cons, insertIdx_append_left _ _ _ _ hiB]
      simp
    · rw [hpB.length_eq]; simp; omega
    · intro y hy
      have hyx : y ≠ x := fun e => hxA' (e ▸ hy)
      obtain ⟨h1', h2', h3'⟩ := hA y (by simp [hy])
      exact ⟨h1', h2', by rw [hcount_ne y hyx]; exact h3'⟩
    · intro y hy
      rcases List.mem_cons.mp (hpB.mem_iff.mp hy) with hy | hy
      · subst hy; exact ⟨hx1, hxr⟩
      · exact hB y hy
    · have hp : A' ++ B.insertIdx i x ~ x :: A' ++ B :=
        ((hpB.append_left A').trans List.perm_middle)
      exact hp.nodup_iff.mpr (by simpa using hnd)
    · rw [hpB.count_eq, count_cons']
      rw [count_cons'] at h1; omega
    · rw [hpB.count_eq, count_cons', count_append_single, hP1]; omega

theorem st_stepT {N r n : ℕ} {P B : List ℕ} (h : St N r n P [] B) (hN2 : r + 2 ≤ N) :
    St N (r + 1) (n + 1) (P ++ [r + 1]) ((r + 1) :: B) [] := by
  obtain ⟨hL, hN, hPl, hlen, hP, hA, hB, hcnt, hnd, h1, hP1⟩ := h
  have hc0 : P.count (r + 1) = 0 :=
    List.count_eq_zero_of_not_mem (fun hm => by have := (hP _ hm).2; omega)
  have hrB : r + 1 ∉ B := fun hm => by have := (hB _ hm).2; omega
  have hcount_ne : ∀ y, y ≠ r + 1 → (P ++ [r + 1]).count y = P.count y := by
    intro y hy; rw [count_append_single]; simp [Ne.symm hy]
  have hcount_r : (P ++ [r + 1]).count (r + 1) = 1 := by rw [count_append_single]; simp [hc0]
  refine ⟨?_, hN2, by simp [hPl], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [L_succ, hL, ← hPl, List.nil_append, step_cons, hc0, List.insertIdx_zero,
      show N - (r + 1) = (N - (r + 1 + 1)) + 1 by omega, List.range'_succ]
    simp [Nat.add_assoc]
  · simp at hlen ⊢; omega
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · have := hP y hy; omega
    · simp at hy; omega
  · intro y hy
    rcases List.mem_cons.mp hy with hy | hy
    · subst hy; refine ⟨by omega, le_rfl, ?_⟩; rw [hcount_r]; omega
    · have hyr : y ≠ r + 1 := fun e => hrB (e ▸ hy)
      have := hB y hy
      exact ⟨this.1, by omega, by rw [hcount_ne y hyr]; exact hcnt y⟩
  · simp
  · intro y
    by_cases hy : y = r + 1
    · subst hy; rw [hcount_r]; omega
    · rw [hcount_ne y hy]; have := hcnt y; omega
  · simpa [List.nodup_cons, hrB] using hnd
  · rw [count_cons']; simp at h1 ⊢
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp at h1; simp [h1]
    · have : min r 1 = 1 := by omega
      rw [this] at h1; simp [h1]; omega
  · rw [count_append_single, hP1]; simp at h1 ⊢
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp at h1; simp [h1]
    · have : min r 1 = 1 := by omega
      rw [this] at h1; have : r + 1 ≠ 1 := by omega
      simp [this, h1]; omega

theorem st_bound {N r n : ℕ} {P A B : List ℕ} (h : St N r n P A B) : n ≤ r * (r + 1) := by
  obtain ⟨_, _, hPl, _, hP, _, _, hcnt, _⟩ := h
  have hsum : ∑ y ∈ Finset.Icc 1 r, (P : Multiset ℕ).count y = Multiset.card (P : Multiset ℕ) :=
    Multiset.sum_count_eq_card (by intro y hy; simpa using hP y (by simpa using hy))
  have hle : ∑ y ∈ Finset.Icc 1 r, (P : Multiset ℕ).count y ≤ (Finset.Icc 1 r).card • (r + 1) :=
    Finset.sum_le_card_nsmul _ _ _ (by intro y _; simpa using hcnt y)
  rw [hsum, Multiset.coe_card, Nat.card_Icc, Nat.add_sub_cancel] at hle
  change P.length ≤ r * (r + 1) at hle
  omega

theorem rowEnd {N r : ℕ} : ∀ k n P A B, r * (r + 1) - n = k → St N r n P A B →
    ∃ n' P' B', St N r n' P' [] B' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n P A B hk h
    match A, h with
    | [], h => exact ⟨n, P, B, h⟩
    | x :: A', h =>
      obtain ⟨A₂, B₂, h2⟩ := st_stepA h
      have hb := st_bound h2
      exact ih (r * (r + 1) - (n + 1)) (by omega) (n + 1) _ A₂ B₂ rfl h2

theorem exists_end (N : ℕ) : ∀ r, r + 1 ≤ N → ∃ n P B, St N r n P [] B := by
  intro r
  induction r with
  | zero => intro hN; exact ⟨0, [], [], st_init N hN⟩
  | succ r ih =>
    intro hN
    obtain ⟨n, P, B, h⟩ := ih (by omega)
    exact rowEnd _ _ _ _ _ rfl (st_stepT h (by omega))

end OeisA355080
