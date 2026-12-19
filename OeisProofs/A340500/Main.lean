import OeisProofs.A340500.Basic

/-!
# OEIS A340500: final statements

`a` is OEIS A340488 (offset 1: `a 1 = 0`, `a (n+1) = a n XOR #{m < n : a m = a n}`;
see `OeisA340488.a_rec`, `OeisA340488.a_values`), and
`runMax n = (Finset.Icc 1 n).sup a = max (a 1, …, a n)` is OEIS A340500.

* `runMax_values`: the first 40 terms of A340500 (computed from the first 40 terms of A340488).
* `a_le_runMax`, `runMax_mono`, `runMax_attained`: basic facts.
* `sigrist_A340500`: **Sigrist's conjecture** `a n &&& runMax n = a n` for all `n ≥ 1`.
* `values_seen`: the values among `a 1, …, a n` are exactly `0, 1, …, runMax n`.
* `runMax_succ_le`, `runMax_new`, `runMax_old`: the running maximum rises exactly when a value
  appears for the first time, and then by exactly `1` (the new value is `runMax n + 1`).
* `first_occurrence_strictMono`, `runMax_first_occurrence`: values appear for the first time
  in the order `0, 1, 2, …` (A340494 is strictly increasing), and at the first occurrence of `v`
  the running maximum is `v`.
-/

namespace OeisA340488

/-- The first 40 terms of A340500. -/
theorem runMax_values : (List.range' 1 40).map runMax =
    [0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 5, 5, 5,
     6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] := by
  decide +kernel

/-- Recurrence of the running maximum. -/
theorem runMax_succ (n : ℕ) : runMax (n + 1) = max (runMax n) (a (n + 1)) := runMax_succ' n

theorem a_le_runMax (n m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ n) : a m ≤ runMax n :=
  Finset.le_sup (f := a) (Finset.mem_Icc.mpr ⟨h1, h2⟩)

theorem runMax_mono {m n : ℕ} (h : m ≤ n) : runMax m ≤ runMax n :=
  Finset.sup_mono (Finset.Icc_subset_Icc le_rfl h)

theorem runMax_attained (n : ℕ) (hn : 1 ≤ n) : ∃ m, 1 ≤ m ∧ m ≤ n ∧ a m = runMax n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s, hs, e⟩ := exists_Mp t
  exact ⟨s + 1, by omega, by omega, by rw [a_eq_pos, e, runMax_eq_Mp]⟩

/-- **Sigrist's conjecture** (A340500, Jan 13 2021): every term of A340488 is a bitwise submask
of the running maximum, `a(n) AND A340500(n) = a(n)`. -/
theorem sigrist_A340500 (n : ℕ) (hn : 1 ≤ n) : a n &&& runMax n = a n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [runMax_eq_Mp, a_eq_pos]
  exact pos_and_Mp t

/-- The values among `a 1, …, a n` form the initial segment `[0, runMax n]`. -/
theorem values_seen (n : ℕ) (hn : 1 ≤ n) (v : ℕ) :
    (∃ m, 1 ≤ m ∧ m ≤ n ∧ a m = v) ↔ v ≤ runMax n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  constructor
  · rintro ⟨m, h1, h2, rfl⟩; exact a_le_runMax _ m h1 h2
  · intro hv
    rw [runMax_eq_Mp] at hv
    obtain ⟨s, hs, e⟩ := seen_of_le_Mp t v hv
    exact ⟨s + 1, by omega, by omega, by rw [a_eq_pos, e]⟩

/-- The running maximum increases by at most `1` per term. -/
theorem runMax_succ_le (n : ℕ) : runMax (n + 1) ≤ runMax n + 1 := by
  rcases n with _ | t
  · rw [runMax_succ, runMax_zero, show a 1 = 0 from rfl]; simp
  · rw [runMax_eq_Mp, runMax_eq_Mp]; exact Mp_succ_le t

/-- At a first appearance the new value is `runMax n + 1`, and the maximum rises by exactly `1`. -/
theorem runMax_new (n : ℕ) (hn : 1 ≤ n) (hnew : ∀ m, 1 ≤ m → m ≤ n → a m ≠ a (n + 1)) :
    a (n + 1) = runMax n + 1 ∧ runMax (n + 1) = runMax n + 1 := by
  have hgt : runMax n < a (n + 1) := by
    by_contra hc
    obtain ⟨m, h1, h2, e⟩ := (values_seen n hn (a (n + 1))).2 (by omega)
    exact hnew m h1 h2 e
  have h1 := runMax_succ_le n
  rw [runMax_succ] at h1 ⊢
  constructor <;> omega

/-- When `a (n + 1)` is not new, the maximum does not change. -/
theorem runMax_old (n : ℕ) (hold : ∃ m, 1 ≤ m ∧ m ≤ n ∧ a m = a (n + 1)) :
    runMax (n + 1) = runMax n := by
  obtain ⟨m, h1, h2, e⟩ := hold
  have := a_le_runMax n m h1 h2
  rw [runMax_succ]; omega

/-- The first occurrences (A340494) are strictly increasing: new values appear in the order
`0, 1, 2, …`. -/
theorem first_occurrence_strictMono :
    StrictMono (fun v => Nat.nth (fun i => 1 ≤ i ∧ a i = v) 0) := by
  show StrictMono (fun v => b 1 v)
  apply strictMono_nat_of_lt_succ
  intro v
  obtain ⟨h1, h2, -⟩ := b_spec 1 (v + 1) le_rfl
  obtain ⟨t, ht⟩ : ∃ t, b 1 (v + 1) = t + 1 := ⟨b 1 (v + 1) - 1, by omega⟩
  rw [ht, a_eq_pos] at h2
  obtain ⟨s, hs, e⟩ := seen_of_le_Mp t v (by have := le_Mp (le_refl t); omega)
  have hst : s ≠ t := by intro c; rw [c] at e; omega
  have : b 1 v ≤ s + 1 := by
    show Nat.nth (isOcc v) (1 - 1) ≤ s + 1
    rw [Nat.sub_self, Nat.nth_zero]
    exact Nat.sInf_le (show isOcc v (s + 1) from ⟨by omega, by rw [a_eq_pos, e]⟩)
  rw [ht]; omega

/-- At the first occurrence of `v`, the running maximum equals `v`. -/
theorem runMax_first_occurrence (v : ℕ) :
    runMax (Nat.nth (fun i => 1 ≤ i ∧ a i = v) 0) = v := by
  show runMax (b 1 v) = v
  obtain ⟨h1, h2, -⟩ := b_spec 1 v le_rfl
  apply le_antisymm
  · by_contra hc
    obtain ⟨m, hm1, hm2, e⟩ := (values_seen (b 1 v) h1 (v + 1)).2 (by omega)
    have hle : b 1 (v + 1) ≤ m := by
      show Nat.nth (isOcc (v + 1)) (1 - 1) ≤ m
      rw [Nat.sub_self, Nat.nth_zero]
      exact Nat.sInf_le (show isOcc (v + 1) m from ⟨hm1, e⟩)
    have := first_occurrence_strictMono (Nat.lt_succ_self v)
    change b 1 v < b 1 (v + 1) at this
    omega
  · have := a_le_runMax (b 1 v) (b 1 v) h1 le_rfl
    omega

end OeisA340488
