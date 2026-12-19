import OeisProofs.A340488.Main
import Mathlib.Data.Nat.Nth

/-!
# OEIS A340488: translation of the walk and k-th occurrences

* `translate`: the walk `x ↦ x ^^^ dep x` commutes with xor-translation: if two moments
  `t` and `t'` look alike up to `x ↦ c ^^^ x` on a set `P` of vertices that contains every
  position visited from `t` during `N` steps, then the walk from `t'` is the translate of the
  walk from `t` during those `N` steps, counts included.
* `second_copy`: the second half of block `h + 1` (the copy of block `h` at `2 ^ h`, starting at
  time `lenQ h + 1`) is exactly the xor-translate by `2 ^ h` of the first `lenQ h` steps.
* `occ`, `b`: the index of the `k`-th occurrence of a value, as `Nat.nth` of the set
  `{i ≥ 1 : a i = v}`, and its characterisation by `pos` and `dep`.
-/

namespace OeisA340488

set_option linter.unusedVariables false

/-- Translation lemma for the rotor walk. -/
theorem translate (t t' c N : ℕ) (P : ℕ → Prop) (hp : pos t' = c ^^^ pos t)
    (hS : ∀ n, n < N → P (pos (t + n)))
    (hd : ∀ x, P x → dep t' (c ^^^ x) = dep t x) :
    ∀ n, n ≤ N → pos (t' + n) = c ^^^ pos (t + n) ∧
      ∀ x, P x → dep (t' + n) (c ^^^ x) = dep (t + n) x := by
  intro n
  induction n with
  | zero => intro _; simpa using ⟨hp, hd⟩
  | succ n ih =>
    intro hn
    obtain ⟨hp', hd'⟩ := ih (by omega)
    have hPn := hS n (by omega)
    refine ⟨?_, ?_⟩
    · rw [← Nat.add_assoc, ← Nat.add_assoc, pos_succ, pos_succ, hp', hd' _ hPn, Nat.xor_assoc]
    · intro x hx
      rw [← Nat.add_assoc, ← Nat.add_assoc, dep_succ, dep_succ, hd' x hx, hp']
      congr 1
      by_cases e : pos (t + n) = x
      · simp [e]
      · have : c ^^^ pos (t + n) ≠ c ^^^ x := fun h => e (xor_right_inj' h)
        simp [e, this]

/-- The copy of block `h` at `2 ^ h` (times `lenQ h + 1 + n`, `n ≤ lenQ h`) is the
xor-translate by `2 ^ h` of the walk at times `n`. -/
theorem second_copy (h : ℕ) :
    ∀ n, n ≤ lenQ h → pos (lenQ h + 1 + n) = 2 ^ h ^^^ pos n ∧
      ∀ x, x < 2 ^ h → dep (lenQ h + 1 + n) (2 ^ h ^^^ x) = dep n x := by
  obtain ⟨p, d, r, -⟩ := start h
  rw [Nat.zero_add] at p
  have hK : 0 < 2 ^ h := by positivity
  have d0 : dep (lenQ h) 0 = 2 ^ h := by
    have := d 0 hK; rwa [Nat.zero_xor, Nat.zero_add, Cp_zero] at this
  have p1 : pos (lenQ h + 1) = 2 ^ h ^^^ pos 0 := by
    rw [pos_succ, p, d0, Nat.zero_xor, pos_zero, Nat.xor_zero]
  have r' : ∀ i, i < lenQ h → pos (0 + i) ^^^ 0 < 2 ^ h := r
  have pre : ∀ w, w < 2 ^ h → dep (lenQ h + 1) (2 ^ h ^^^ w) = dep 0 w := by
    intro w hw
    rw [dep_succ, p, ← two_pow_add_eq_xor hw, dep_zero]
    have hne : (0 : ℕ) ≠ 2 ^ h + w := by omega
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' hne), Nat.add_zero]
    have := frozenB (t := 0) (n := lenQ h) (o := 0) (v := 2 ^ h + w) (k := h) r'
      (by rw [Nat.xor_zero]; omega)
    rw [Nat.zero_add] at this
    rw [this, dep_zero]
  have := translate 0 (lenQ h + 1) (2 ^ h) (lenQ h) (fun x => x < 2 ^ h) p1
    (fun n hn => by have := r n hn; rwa [Nat.xor_zero] at this) pre
  simpa using this

/-! ## Occurrences -/

/-- If the count of `v` at time `t` exceeds `j`, then there is an earlier time at which the walk
is at `v` with exactly `j` earlier departures from `v` (the `(j+1)`-th visit). -/
theorem exists_occ (v j : ℕ) : ∀ t, j < dep t v → ∃ s, s < t ∧ pos s = v ∧ dep s v = j := by
  intro t
  induction t with
  | zero => intro h; rw [dep_zero] at h; omega
  | succ t ih =>
    intro h
    rw [dep_succ] at h
    by_cases hj : j < dep t v
    · obtain ⟨s, hs, h1, h2⟩ := ih hj
      exact ⟨s, by omega, h1, h2⟩
    · by_cases e : pos t = v
      · simp only [e, ite_true] at h
        exact ⟨t, by omega, e, by omega⟩
      · simp only [e, ite_false] at h; omega

/-- The predicate "index `i ≥ 1` with `a i = v`". -/
def isOcc (v : ℕ) (i : ℕ) : Prop := 1 ≤ i ∧ a i = v

instance (v : ℕ) : DecidablePred (isOcc v) := fun i => by unfold isOcc; infer_instance

/-- `b k v`: the index (OEIS offset 1) of the `k`-th occurrence of `v` in A340488 (`k ≥ 1`),
i.e. `Nat.nth` of `{i ≥ 1 : a i = v}` at position `k - 1`. -/
noncomputable def b (k v : ℕ) : ℕ := Nat.nth (isOcc v) (k - 1)

theorem count_isOcc (v t : ℕ) : Nat.count (isOcc v) (t + 1) = dep t v := by
  induction t with
  | zero => simp [Nat.count_succ, isOcc, dep_zero]
  | succ t ih =>
    rw [Nat.count_succ, ih, dep_succ]
    congr 1
    simp only [isOcc, a_eq_pos]
    by_cases e : pos t = v <;> simp [e]

/-- If the walk is at `v` at time `t`, then `a (t + 1)` is the `(dep t v + 1)`-th occurrence
of `v`. -/
theorem b_of_pos {t v : ℕ} (h : pos t = v) : b (dep t v + 1) v = t + 1 := by
  unfold b
  rw [Nat.add_sub_cancel, ← count_isOcc]
  exact Nat.nth_count (p := isOcc v) ⟨by omega, by rw [a_eq_pos]; exact h⟩

theorem b_eq (t v j : ℕ) (h : pos t = v ∧ dep t v = j) : b (j + 1) v = t + 1 := by
  rw [← h.2]; exact b_of_pos h.1

end OeisA340488
