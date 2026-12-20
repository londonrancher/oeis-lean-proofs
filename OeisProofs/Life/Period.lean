import OeisProofs.Life.Basic

/-!
# Eventually periodic evolutions

`Stab s T p` says that from generation `T` on, the evolution of `s` repeats with period `p ≥ 1`.

* `stab_of_eq`: one coincidence `run s (T + p) = run s T` gives `Stab s T p`.
* `stab_least_time`: if moreover `run s (T - 1 + p) ≠ run s (T - 1)` (or `T = 0`), then no `Stab s T' q`
  holds with `T' < T`: `T` is the exact pre-period.
* `stab_least_period`: if `run s (T + q) ≠ run s T` for `0 < q < p`, then no `Stab s T' q` holds
  with `0 < q < p`: `p` is the exact period.
* `stab_card`: populations from `T` on repeat with period `p`.
-/

namespace Life

/-- From generation `T` on, the evolution repeats with period `p ≥ 1`. -/
def Stab (s : Finset C) (T p : ℕ) : Prop := 0 < p ∧ ∀ n, T ≤ n → run s (n + p) = run s n

theorem run_congr {s : Finset C} {a b : ℕ} (h : run s a = run s b) (d : ℕ) :
    run s (a + d) = run s (b + d) := by
  rw [run_add, run_add, h]

theorem stab_of_eq {s : Finset C} {T p : ℕ} (hp : 0 < p) (h : run s (T + p) = run s T) :
    Stab s T p := by
  refine ⟨hp, fun n hn => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show T + d + p = T + p + d by ring]
  exact run_congr h d

theorem Stab.mul {s : Finset C} {T p : ℕ} (h : Stab s T p) (k : ℕ) :
    ∀ n, T ≤ n → run s (n + k * p) = run s n := by
  induction k with
  | zero => intro n _; simp
  | succ k ih =>
    intro n hn
    rw [show n + (k + 1) * p = (n + k * p) + p by ring, h.2 _ (by omega), ih n hn]

theorem Stab.mono {s : Finset C} {T p : ℕ} (h : Stab s T p) {T' : ℕ} (hT : T ≤ T') : Stab s T' p :=
  ⟨h.1, fun n hn => h.2 n (le_trans hT hn)⟩

/-- Reduction of an index modulo the period. -/
theorem Stab.run_mod {s : Finset C} {T p : ℕ} (h : Stab s T p) (n : ℕ) (hn : T ≤ n) :
    run s n = run s (T + (n - T) % p) := by
  have e : n = T + (n - T) % p + ((n - T) / p) * p := by
    have := Nat.mod_add_div (n - T) p
    rw [mul_comm] at this; omega
  conv_lhs => rw [e]
  exact h.mul _ _ (by omega)

theorem Stab.card_mod {s : Finset C} {T p : ℕ} (h : Stab s T p) (n : ℕ) (hn : T ≤ n) :
    (run s n).card = (run s (T + (n - T) % p)).card := by
  rw [h.run_mod n hn]

/-- If the evolution is periodic from `T + 1` with period `p` but `run s (T + p) ≠ run s T`, then
the configuration at generation `T` never comes back. -/
theorem never_back {s : Finset C} {T p : ℕ} (hp : 0 < p) (h1 : run s (T + 1 + p) = run s (T + 1))
    (hne : run s (T + p) ≠ run s T) : ∀ q, 0 < q → run s (T + q) ≠ run s T := by
  intro q hq hq'
  have hS : Stab s (T + 1) p := stab_of_eq hp h1
  have hQ : Stab s T q := stab_of_eq hq hq'
  apply hne
  have a1 : run s (T + p * q) = run s T := by
    exact hQ.mul p T le_rfl
  have a2 : run s (T + p * q) = run s (T + p) := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have := hS.mul r (T + p) (by omega)
    rw [show T + p + r * p = T + p * (r + 1) by ring] at this
    exact this
  rw [← a1, a2]

/-- `T` is the least pre-period. -/
theorem stab_least_time {s : Finset C} {T p : ℕ} (hp : 0 < p) (h : run s (T + p) = run s T)
    (hpre : T = 0 ∨ run s (T - 1 + p) ≠ run s (T - 1)) :
    ∀ T' q, Stab s T' q → T ≤ T' := by
  intro T' q hq
  by_contra hlt
  push Not at hlt
  rcases hpre with h0 | hne
  · omega
  have h1 : run s (T - 1 + 1 + p) = run s (T - 1 + 1) := by
    rw [show T - 1 + 1 = T by omega]; exact h
  exact never_back hp h1 hne q hq.1 (hq.2 _ (by omega))

/-- `p` is the least period. -/
theorem stab_least_period {s : Finset C} {T p : ℕ} (h : run s (T + p) = run s T)
    (hq : ∀ q, 0 < q → q < p → run s (T + q) ≠ run s T) :
    ∀ T' q, Stab s T' q → p ≤ q := by
  intro T' q hQ
  by_contra hlt
  push Not at hlt
  have hp : 0 < p := by have := hQ.1; omega
  have hS : Stab s T p := stab_of_eq hp h
  -- pick `m = T + r` with `m ≥ T'`
  set m := T + T' * p with hm
  have hm1 : run s (m + q) = run s m := hQ.2 m (by
    have : T' ≤ T' * p := Nat.le_mul_of_pos_right T' hp
    omega)
  have e1 : run s m = run s T := by rw [hm]; exact hS.mul T' T le_rfl
  have e2 : run s (m + q) = run s (T + q) := by
    rw [show m + q = T + q + T' * p by rw [hm]; ring]; exact hS.mul T' (T + q) (by omega)
  exact hq q hQ.1 hlt (by rw [← e2, hm1, e1])

theorem stab_card {s : Finset C} {T p : ℕ} (h : Stab s T p) :
    ∀ n, T ≤ n → (run s (n + p)).card = (run s n).card := by
  intro n hn; rw [h.2 n hn]

/-- Once empty, always empty. -/
theorem run_empty_of {s : Finset C} {T : ℕ} (h : run s T = ∅) : ∀ n, T ≤ n → run s n = ∅ := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => simpa using h
  | succ d ih => rw [← Nat.add_assoc, run_succ, ih (by omega), step_empty]

end Life
