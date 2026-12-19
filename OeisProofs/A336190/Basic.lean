import OeisProofs.A336190.Defs

/-!
# A336033: basic structure and the link with A340488

* `build_eq`: `build n = [A336033 1, …, A336033 n]`.
* `A336033_def`: the defining property, in the exact OEIS form.
* `xor_build_eq_pos`: the XOR of the first `t` terms of A336033 is `pos t = a (t + 1)` of
  A340488, and `A336033_eq_dep`: `A336033 (t + 1) = dep t (pos t)`.
-/

namespace OeisA336190

open OeisA340488

theorem xor_eq_zero_iff (x y : ℕ) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· ^^^ y) h
    simpa [Nat.xor_assoc] using this
  · rintro rfl; exact Nat.xor_self x

theorem foldl_xor (x : ℕ) (L : List ℕ) : L.foldl (· ^^^ ·) x = x ^^^ xorL L := by
  induction L generalizing x with
  | nil => simp [xorL]
  | cons y L ih =>
    simp only [xorL, List.foldl_cons] at ih ⊢
    rw [ih, ih (0 ^^^ y), Nat.zero_xor, Nat.xor_assoc]

theorem xorL_append (A B : List ℕ) : xorL (A ++ B) = xorL A ^^^ xorL B := by
  unfold xorL
  rw [List.foldl_append]
  exact foldl_xor _ B

theorem xorL_drop (L : List ℕ) (j : ℕ) : xorL (L.drop j) = xorL (L.take j) ^^^ xorL L := by
  have h := xorL_append (L.take j) (L.drop j)
  rw [List.take_append_drop] at h
  rw [h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem build_succ (n : ℕ) : build (n + 1) = build n ++ [nextTerm (build n)] := by
  unfold build
  rw [Function.iterate_succ_apply']
  rfl

theorem length_build (n : ℕ) : (build n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [build_succ, List.length_append, ih]; rfl

theorem take_build (n m : ℕ) : (build (n + m)).take n = build n := by
  induction m with
  | zero => rw [Nat.add_zero]; exact List.take_of_length_le (by rw [length_build])
  | succ m ih =>
    rw [← Nat.add_assoc, build_succ, List.take_append_of_le_length (by rw [length_build]; omega),
      ih]

theorem A336033_succ (n : ℕ) : A336033 (n + 1) = nextTerm (build n) := by
  unfold A336033
  rw [build_succ, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by rw [length_build]),
    length_build, Nat.sub_self]
  rfl

theorem A336033_zero : A336033 0 = 0 := rfl

/-- `build n` lists the first `n` terms. -/
theorem build_eq (n : ℕ) : build n = (List.range' 1 n).map A336033 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [build_succ, List.range'_concat, List.map_append, ← ih, List.map_singleton,
      ← A336033_succ]
    simp [Nat.add_comm]

/-- **Faithfulness.** For `n ≥ 1`, `A336033 n` is the number of `k` with `1 ≤ k < n` and
`A336033 k XOR … XOR A336033 (n - 1) = 0`. -/
theorem A336033_def (n : ℕ) (hn : 1 ≤ n) :
    A336033 n = ((List.range' 1 (n - 1)).filter
      (fun k => xorL ((List.range' k (n - k)).map A336033) == 0)).length := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [A336033_succ, nextTerm, length_build, Nat.add_sub_cancel, List.range'_eq_map_range,
    List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro j hj
  rw [List.mem_range] at hj
  simp only [Function.comp_apply, build_eq, ← List.map_drop, List.drop_range']
  congr 4 <;> omega

/-- XOR of the first `t` terms. -/
def X (t : ℕ) : ℕ := xorL (build t)

theorem X_succ (t : ℕ) : X (t + 1) = X t ^^^ A336033 (t + 1) := by
  unfold X
  rw [build_succ, xorL_append, A336033_succ]
  simp [xorL]

/-- `A336033 (t + 1)` counts the `j < t` with `X j = X t`. -/
theorem A336033_succ_countP (t : ℕ) :
    A336033 (t + 1) = (List.range t).countP (fun j => X j == X t) := by
  rw [A336033_succ, nextTerm, length_build, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro j hj
  rw [List.mem_range] at hj
  have ht : (build t).take j = build j := by
    have := take_build j (t - j)
    rwa [show j + (t - j) = t by omega] at this
  simp only [beq_iff_eq, xorL_drop, ht, xor_eq_zero_iff]
  rfl

theorem dep_eq_countP (t x : ℕ) : dep t x = (List.range t).countP (fun j => pos j == x) := by
  unfold dep
  rw [earlier_eq, List.count_reverse, List.count, List.countP_map]
  rfl

/-- The XOR of the first `t` terms of A336033 is the term `a (t + 1) = pos t` of A340488. -/
theorem xor_build_eq_pos (t : ℕ) : X t = pos t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | t
    · rfl
    · have hc : A336033 (t + 1) = dep t (pos t) := by
        rw [A336033_succ_countP, dep_eq_countP, ih t (by omega)]
        apply List.countP_congr
        intro j hj
        rw [List.mem_range] at hj
        rw [ih j (by omega)]
      rw [X_succ, ih t (by omega), hc, pos_succ]

/-- `A336033 (t + 1)` is the number of earlier departures from the current vertex of the
A340488 walk. -/
theorem A336033_eq_dep (t : ℕ) : A336033 (t + 1) = dep t (pos t) := by
  rw [A336033_succ_countP, dep_eq_countP]
  apply List.countP_congr
  intro j _
  rw [xor_build_eq_pos, xor_build_eq_pos]

end OeisA336190
