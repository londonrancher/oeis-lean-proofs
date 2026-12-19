import OeisProofs.A355080.Defs

/-! Generic list lemmas about `insertIdx`, and the elementary properties of `step` / `L`. -/

namespace OeisA355080

open List

theorem insertIdx_append_length (P Q : List ℕ) (i x : ℕ) :
    (P ++ Q).insertIdx (P.length + i) x = P ++ Q.insertIdx i x := by
  induction P with
  | nil => simp
  | cons p P ih =>
    rw [List.length_cons, show P.length + 1 + i = (P.length + i) + 1 by omega,
      List.cons_append, List.insertIdx_succ_cons, ih, List.cons_append]

theorem insertIdx_append_left (A B : List ℕ) (i x : ℕ) (h : i ≤ A.length) :
    (A ++ B).insertIdx i x = A.insertIdx i x ++ B := by
  induction A generalizing i with
  | nil =>
    simp at h; subst h; simp
  | cons p A ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.cons_append, List.insertIdx_succ_cons]
      rw [ih k (by simp at h; omega)]

theorem L_zero (N : ℕ) : L N 0 = List.range' 1 N := by simp [L]

theorem L_succ (N n : ℕ) : L N (n + 1) = step (L N n) n := by
  simp [L, List.range_succ, List.foldl_append]

/-- The count used in pass `n` is at least `1` (the entry itself is counted). -/
theorem count_take_pos (l : List ℕ) (n : ℕ) (h : n < l.length) :
    1 ≤ (l.take (n + 1)).count (l.getD n 0) := by
  apply List.count_pos_iff.mpr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  have hl : n < (l.take (n + 1)).length := by simp; omega
  have : (l.take (n + 1))[n]'hl = l[n] := List.getElem_take
  rw [← this]
  exact List.getElem_mem hl

theorem count_take_le (l : List ℕ) (n x : ℕ) : (l.take (n + 1)).count x ≤ n + 1 :=
  (List.count_le_length).trans (by simp)

theorem length_step (l : List ℕ) (n : ℕ) (h : n + (l.take (n + 1)).count (l.getD n 0) ≤ l.length) :
    (step l n).length = l.length + 1 := by
  unfold step
  exact List.length_insertIdx_of_le_length h _

theorem length_L (N n : ℕ) (h : n ≤ N) : (L N n).length = N + n := by
  induction n with
  | zero => simp [L_zero]
  | succ n ih =>
    rw [L_succ, length_step, ih (by omega)]
    · omega
    · rw [ih (by omega)]; have := count_take_le (L N n) n ((L N n).getD n 0); omega

/-- Pass `n` does not change entries at indices `≤ n`. -/
theorem getD_step (l : List ℕ) (n i : ℕ) (hi : i ≤ n) (hn : n < l.length) :
    (step l n).getD i 0 = l.getD i 0 := by
  unfold step
  have h1 := count_take_pos l n hn
  generalize (l.take (n + 1)).count (l.getD n 0) = c at h1 ⊢
  generalize l.getD n 0 = x
  by_cases hlen : l.length < n + c
  · rw [List.insertIdx_of_length_lt hlen]
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_insertIdx_of_lt (by omega)]

theorem getD_L_stable (N m n i : ℕ) (him : i < m) (hmn : m ≤ n) (hn : n ≤ N) :
    (L N n).getD i 0 = (L N m).getD i 0 := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [L_succ, getD_step _ _ _ (by omega) (by rw [length_L _ _ (by omega)]; omega), ih (by omega)]

theorem step_append (l T : List ℕ) (n : ℕ) (hn : n < l.length)
    (hc : n + (l.take (n + 1)).count (l.getD n 0) ≤ l.length) :
    step (l ++ T) n = step l n ++ T := by
  unfold step
  have hg : (l ++ T).getD n 0 = l.getD n 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hn]
  have ht : (l ++ T).take (n + 1) = l.take (n + 1) := List.take_append_of_le_length (by omega)
  rw [hg, ht, insertIdx_append_left _ _ _ _ hc]

theorem L_append (N M n : ℕ) (hNM : N ≤ M) (hn : n ≤ N) :
    L M n = L N n ++ List.range' (N + 1) (M - N) := by
  induction n with
  | zero =>
    rw [L_zero, L_zero, show N + 1 = 1 + N by omega, List.range'_append_1]
    congr 1; omega
  | succ n ih =>
    rw [L_succ, L_succ, ih (by omega), step_append]
    · rw [length_L _ _ (by omega)]; omega
    · rw [length_L _ _ (by omega)]; have := count_take_le (L N n) n ((L N n).getD n 0); omega

/-- `a (i+1)` is the entry at index `i` of the working list, for any `N` and any time `m > i`. -/
theorem a_eq (N m i : ℕ) (him : i < m) (hm : m ≤ N) : a (i + 1) = (L N m).getD i 0 := by
  have h1 : a (i + 1) = (L (i + 1) (i + 1)).getD i 0 := by
    simp only [a, matlab, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
  rw [h1, getD_L_stable N (i + 1) m i (by omega) (by omega) hm, L_append (i + 1) N (i + 1) (by omega) le_rfl,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [length_L _ _ le_rfl]; omega)]

/-- Key computation: pass `|P|` on `P ++ x :: rest`. -/
theorem step_cons (P rest : List ℕ) (x : ℕ) :
    step (P ++ x :: rest) P.length = P ++ x :: rest.insertIdx (P.count x) x := by
  unfold step
  have hg : (P ++ x :: rest).getD P.length 0 = x := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]; simp
  have ht : (P ++ x :: rest).take (P.length + 1) = P ++ [x] := by
    rw [List.take_append, List.take_of_length_le (by omega)]; simp
  rw [hg, ht, List.count_append, List.count_singleton_self,
    show P.length + (P.count x + 1) = P.length + (P.count x + 1) from rfl,
    insertIdx_append_length, List.insertIdx_succ_cons]

end OeisA355080
