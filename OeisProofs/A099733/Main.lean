import OeisProofs.A099733.ChkA
import OeisProofs.A099733.ChkB
import OeisProofs.A099733.ChkC
import OeisProofs.A099733.ChkD
import Mathlib.Tactic.IntervalCases

/-!
# A099733: final populations of solid `n × n` squares in Conway's Game of Life

OEIS A099733 (offset 1): `a(n)` is the number of live cells after a solid `n × n` square has
reached a static state or a constant-population loop. DATA: `a(1..28)`.

For every `n ≤ 29` we prove, by a kernel run of the fast model, the exact eventual behaviour of
`sq n` (the cells `(x, y)` with `0 ≤ x, y < n`):

* `fate_n`: `Stab (sq n) T p` (periodic from generation `T` with period `p`), `T` is the least
  such generation (`least_time`), `p` the least period (`least_period`);
* `a099733_final`: for `n = 1, …, 28`, `∀ t ≥ T n, (run (sq n) t).card = DATA[n-1]`;
* `pop_sharp_n`: the least `m` with `∀ t ≥ m, card = a(n)`;
* the comment's classification: empty for `n ∈ {1,4,8,12,15,20}`, a nonempty still life for
  `n ∈ {2,5,6,10,13,14,16,18,22,24,26,28}`, an exact period-2 loop with constant population
  for `n ∈ {3,7,9,11,17,19,21,23,25,27}`. The comment lists `n = 27` as static; it is not: it
  ends in an exact period-2 loop (`loop27`) and never becomes static (`not_static27`);
* `sq29_even`, `sq29_odd`: for `n = 29`, from generation 154 on the population is 128 at even and
  120 at odd generations, and `154` is sharp for this (both parities).
* EXAMPLE: the 5 × 5 square is a still life from generation 11 on (and not before), with 24 cells.
-/

namespace OeisA099733

open Life OeisA099733.Fast

theorem final1 : ∀ t, T 1 ≤ t → (run (sq 1) t).card = 0 := by
  intro t ht
  rw [card_eq chk1 t ht]
  simp only [show p 1 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final2 : ∀ t, T 2 ≤ t → (run (sq 2) t).card = 4 := by
  intro t ht
  rw [card_eq chk2 t ht]
  simp only [show p 2 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final3 : ∀ t, T 3 ≤ t → (run (sq 3) t).card = 12 := by
  intro t ht
  rw [card_eq chk3 t ht]
  rcases Nat.mod_two_eq_zero_or_one (t - T 3) with h | h <;>
    simp only [show p 3 = 2 from rfl, h] <;> rfl

theorem final4 : ∀ t, T 4 ≤ t → (run (sq 4) t).card = 0 := by
  intro t ht
  rw [card_eq chk4 t ht]
  simp only [show p 4 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final5 : ∀ t, T 5 ≤ t → (run (sq 5) t).card = 24 := by
  intro t ht
  rw [card_eq chk5 t ht]
  simp only [show p 5 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final6 : ∀ t, T 6 ≤ t → (run (sq 6) t).card = 8 := by
  intro t ht
  rw [card_eq chk6 t ht]
  simp only [show p 6 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final7 : ∀ t, T 7 ≤ t → (run (sq 7) t).card = 12 := by
  intro t ht
  rw [card_eq chk7 t ht]
  rcases Nat.mod_two_eq_zero_or_one (t - T 7) with h | h <;>
    simp only [show p 7 = 2 from rfl, h] <;> rfl

theorem final8 : ∀ t, T 8 ≤ t → (run (sq 8) t).card = 0 := by
  intro t ht
  rw [card_eq chk8 t ht]
  simp only [show p 8 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final9 : ∀ t, T 9 ≤ t → (run (sq 9) t).card = 52 := by
  intro t ht
  rw [card_eq chk9 t ht]
  rcases Nat.mod_two_eq_zero_or_one (t - T 9) with h | h <;>
    simp only [show p 9 = 2 from rfl, h] <;> rfl

theorem final10 : ∀ t, T 10 ≤ t → (run (sq 10) t).card = 8 := by
  intro t ht
  rw [card_eq chk10 t ht]
  simp only [show p 10 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final11 : ∀ t, T 11 ≤ t → (run (sq 11) t).card = 12 := by
  intro t ht
  rw [card_eq chk11 t ht]
  rcases Nat.mod_two_eq_zero_or_one (t - T 11) with h | h <;>
    simp only [show p 11 = 2 from rfl, h] <;> rfl

theorem final12 : ∀ t, T 12 ≤ t → (run (sq 12) t).card = 0 := by
  intro t ht
  rw [card_eq chk12 t ht]
  simp only [show p 12 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final13 : ∀ t, T 13 ≤ t → (run (sq 13) t).card = 4 := by
  intro t ht
  rw [card_eq chk13 t ht]
  simp only [show p 13 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final14 : ∀ t, T 14 ≤ t → (run (sq 14) t).card = 8 := by
  intro t ht
  rw [card_eq chk14 t ht]
  simp only [show p 14 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final15 : ∀ t, T 15 ≤ t → (run (sq 15) t).card = 0 := by
  intro t ht
  rw [card_eq chk15 t ht]
  simp only [show p 15 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final16 : ∀ t, T 16 ≤ t → (run (sq 16) t).card = 56 := by
  intro t ht
  rw [card_eq chk16 t ht]
  simp only [show p 16 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final17 : ∀ t, T 17 ≤ t → (run (sq 17) t).card = 72 := by
  intro t ht
  rw [card_eq chk17 t ht]
  rcases Nat.mod_two_eq_zero_or_one (t - T 17) with h | h <;>
    simp only [show p 17 = 2 from rfl, h] <;> rfl

theorem final18 : ∀ t, T 18 ≤ t → (run (sq 18) t).card = 40 := by
  intro t ht
  rw [card_eq chk18 t ht]
  simp only [show p 18 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final19 : ∀ t, T 19 ≤ t → (run (sq 19) t).card = 60 := by
  intro t ht
  rw [card_eq chk19 t ht]
  rcases Nat.mod_two_eq_zero_or_one (t - T 19) with h | h <;>
    simp only [show p 19 = 2 from rfl, h] <;> rfl

theorem final20 : ∀ t, T 20 ≤ t → (run (sq 20) t).card = 0 := by
  intro t ht
  rw [card_eq chk20 t ht]
  simp only [show p 20 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final21 : ∀ t, T 21 ≤ t → (run (sq 21) t).card = 52 := by
  intro t ht
  rw [card_eq chk21 t ht]
  rcases Nat.mod_two_eq_zero_or_one (t - T 21) with h | h <;>
    simp only [show p 21 = 2 from rfl, h] <;> rfl

theorem final22 : ∀ t, T 22 ≤ t → (run (sq 22) t).card = 24 := by
  intro t ht
  rw [card_eq chk22 t ht]
  simp only [show p 22 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final23 : ∀ t, T 23 ≤ t → (run (sq 23) t).card = 92 := by
  intro t ht
  rw [card_eq chk23 t ht]
  rcases Nat.mod_two_eq_zero_or_one (t - T 23) with h | h <;>
    simp only [show p 23 = 2 from rfl, h] <;> rfl

theorem final24 : ∀ t, T 24 ≤ t → (run (sq 24) t).card = 48 := by
  intro t ht
  rw [card_eq chk24 t ht]
  simp only [show p 24 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final25 : ∀ t, T 25 ≤ t → (run (sq 25) t).card = 28 := by
  intro t ht
  rw [card_eq chk25 t ht]
  rcases Nat.mod_two_eq_zero_or_one (t - T 25) with h | h <;>
    simp only [show p 25 = 2 from rfl, h] <;> rfl

theorem final26 : ∀ t, T 26 ≤ t → (run (sq 26) t).card = 96 := by
  intro t ht
  rw [card_eq chk26 t ht]
  simp only [show p 26 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

theorem final27 : ∀ t, T 27 ≤ t → (run (sq 27) t).card = 312 := by
  intro t ht
  rw [card_eq chk27 t ht]
  rcases Nat.mod_two_eq_zero_or_one (t - T 27) with h | h <;>
    simp only [show p 27 = 2 from rfl, h] <;> rfl

theorem final28 : ∀ t, T 28 ≤ t → (run (sq 28) t).card = 40 := by
  intro t ht
  rw [card_eq chk28 t ht]
  simp only [show p 28 = 1 from rfl, Nat.mod_one, Nat.add_zero]
  rfl

/-- The DATA: for `n = 1, …, 28`, the population is `DATA[n-1]` from generation `T n` on. -/
theorem a099733_final : ∀ n, 1 ≤ n → n ≤ 28 → ∀ t, T n ≤ t → (run (sq n) t).card = DATA.getD (n - 1) 0 := by
  intro n h1 h2
  interval_cases n
  · exact final1
  · exact final2
  · exact final3
  · exact final4
  · exact final5
  · exact final6
  · exact final7
  · exact final8
  · exact final9
  · exact final10
  · exact final11
  · exact final12
  · exact final13
  · exact final14
  · exact final15
  · exact final16
  · exact final17
  · exact final18
  · exact final19
  · exact final20
  · exact final21
  · exact final22
  · exact final23
  · exact final24
  · exact final25
  · exact final26
  · exact final27
  · exact final28

/-- The population of `sq 1` is constantly 0 from generation `m` on iff `m ≥ 1`. -/
theorem pop_sharp1 (m : ℕ) : (∀ t, m ≤ t → (run (sq 1) t).card = 0) ↔ 1 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 0 (by omega)
    rw [card_val chk1 0 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 1 ≤ t
    · exact final1 t htT
    · have hlt : t < T 1 + p 1 := by omega
      have h3 : 1 ≤ t := le_trans hm ht
      rw [card_val chk1 t ⟨by simp only [show S 1 = 0 from rfl]; omega, hlt⟩]
      have h4 : t < 1 := by simp only [show T 1 = 1 from rfl] at htT; omega
      interval_cases t <;> rfl

theorem pop_sharp2 (m : ℕ) : (∀ t, m ≤ t → (run (sq 2) t).card = 4) ↔ True :=
  ⟨fun _ => trivial, fun _ t _ => final2 t (Nat.zero_le _)⟩

/-- The population of `sq 3` is constantly 12 from generation `m` on iff `m ≥ 5`. -/
theorem pop_sharp3 (m : ℕ) : (∀ t, m ≤ t → (run (sq 3) t).card = 12) ↔ 5 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 4 (by omega)
    rw [card_val chk3 4 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 3 ≤ t
    · exact final3 t htT
    · have hlt : t < T 3 + p 3 := by omega
      have h3 : 5 ≤ t := le_trans hm ht
      rw [card_val chk3 t ⟨by simp only [show S 3 = 3 from rfl]; omega, hlt⟩]
      have h4 : t < 5 := by simp only [show T 3 = 5 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 4` is constantly 0 from generation `m` on iff `m ≥ 4`. -/
theorem pop_sharp4 (m : ℕ) : (∀ t, m ≤ t → (run (sq 4) t).card = 0) ↔ 4 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 3 (by omega)
    rw [card_val chk4 3 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 4 ≤ t
    · exact final4 t htT
    · have hlt : t < T 4 + p 4 := by omega
      have h3 : 4 ≤ t := le_trans hm ht
      rw [card_val chk4 t ⟨by simp only [show S 4 = 2 from rfl]; omega, hlt⟩]
      have h4 : t < 4 := by simp only [show T 4 = 4 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 5` is constantly 24 from generation `m` on iff `m ≥ 10`. -/
theorem pop_sharp5 (m : ℕ) : (∀ t, m ≤ t → (run (sq 5) t).card = 24) ↔ 10 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 9 (by omega)
    rw [card_val chk5 9 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 5 ≤ t
    · exact final5 t htT
    · have hlt : t < T 5 + p 5 := by omega
      have h3 : 10 ≤ t := le_trans hm ht
      rw [card_val chk5 t ⟨by simp only [show S 5 = 8 from rfl]; omega, hlt⟩]
      have h4 : t < 11 := by simp only [show T 5 = 11 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 6` is constantly 8 from generation `m` on iff `m ≥ 5`. -/
theorem pop_sharp6 (m : ℕ) : (∀ t, m ≤ t → (run (sq 6) t).card = 8) ↔ 5 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 4 (by omega)
    rw [card_val chk6 4 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 6 ≤ t
    · exact final6 t htT
    · have hlt : t < T 6 + p 6 := by omega
      have h3 : 5 ≤ t := le_trans hm ht
      rw [card_val chk6 t ⟨by simp only [show S 6 = 3 from rfl]; omega, hlt⟩]
      have h4 : t < 5 := by simp only [show T 6 = 5 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 7` is constantly 12 from generation `m` on iff `m ≥ 5`. -/
theorem pop_sharp7 (m : ℕ) : (∀ t, m ≤ t → (run (sq 7) t).card = 12) ↔ 5 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 4 (by omega)
    rw [card_val chk7 4 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 7 ≤ t
    · exact final7 t htT
    · have hlt : t < T 7 + p 7 := by omega
      have h3 : 5 ≤ t := le_trans hm ht
      rw [card_val chk7 t ⟨by simp only [show S 7 = 3 from rfl]; omega, hlt⟩]
      have h4 : t < 5 := by simp only [show T 7 = 5 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 8` is constantly 0 from generation `m` on iff `m ≥ 6`. -/
theorem pop_sharp8 (m : ℕ) : (∀ t, m ≤ t → (run (sq 8) t).card = 0) ↔ 6 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 5 (by omega)
    rw [card_val chk8 5 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 8 ≤ t
    · exact final8 t htT
    · have hlt : t < T 8 + p 8 := by omega
      have h3 : 6 ≤ t := le_trans hm ht
      rw [card_val chk8 t ⟨by simp only [show S 8 = 4 from rfl]; omega, hlt⟩]
      have h4 : t < 6 := by simp only [show T 8 = 6 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 9` is constantly 52 from generation `m` on iff `m ≥ 16`. -/
theorem pop_sharp9 (m : ℕ) : (∀ t, m ≤ t → (run (sq 9) t).card = 52) ↔ 16 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 15 (by omega)
    rw [card_val chk9 15 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 9 ≤ t
    · exact final9 t htT
    · have hlt : t < T 9 + p 9 := by omega
      have h3 : 16 ≤ t := le_trans hm ht
      rw [card_val chk9 t ⟨by simp only [show S 9 = 14 from rfl]; omega, hlt⟩]
      have h4 : t < 16 := by simp only [show T 9 = 16 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 10` is constantly 8 from generation `m` on iff `m ≥ 17`. -/
theorem pop_sharp10 (m : ℕ) : (∀ t, m ≤ t → (run (sq 10) t).card = 8) ↔ 17 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 16 (by omega)
    rw [card_val chk10 16 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 10 ≤ t
    · exact final10 t htT
    · have hlt : t < T 10 + p 10 := by omega
      have h3 : 17 ≤ t := le_trans hm ht
      rw [card_val chk10 t ⟨by simp only [show S 10 = 15 from rfl]; omega, hlt⟩]
      have h4 : t < 17 := by simp only [show T 10 = 17 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 11` is constantly 12 from generation `m` on iff `m ≥ 32`. -/
theorem pop_sharp11 (m : ℕ) : (∀ t, m ≤ t → (run (sq 11) t).card = 12) ↔ 32 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 31 (by omega)
    rw [card_val chk11 31 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 11 ≤ t
    · exact final11 t htT
    · have hlt : t < T 11 + p 11 := by omega
      have h3 : 32 ≤ t := le_trans hm ht
      rw [card_val chk11 t ⟨by simp only [show S 11 = 30 from rfl]; omega, hlt⟩]
      have h4 : t < 32 := by simp only [show T 11 = 32 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 12` is constantly 0 from generation `m` on iff `m ≥ 9`. -/
theorem pop_sharp12 (m : ℕ) : (∀ t, m ≤ t → (run (sq 12) t).card = 0) ↔ 9 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 8 (by omega)
    rw [card_val chk12 8 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 12 ≤ t
    · exact final12 t htT
    · have hlt : t < T 12 + p 12 := by omega
      have h3 : 9 ≤ t := le_trans hm ht
      rw [card_val chk12 t ⟨by simp only [show S 12 = 7 from rfl]; omega, hlt⟩]
      have h4 : t < 9 := by simp only [show T 12 = 9 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 13` is constantly 4 from generation `m` on iff `m ≥ 18`. -/
theorem pop_sharp13 (m : ℕ) : (∀ t, m ≤ t → (run (sq 13) t).card = 4) ↔ 18 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 17 (by omega)
    rw [card_val chk13 17 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 13 ≤ t
    · exact final13 t htT
    · have hlt : t < T 13 + p 13 := by omega
      have h3 : 18 ≤ t := le_trans hm ht
      rw [card_val chk13 t ⟨by simp only [show S 13 = 16 from rfl]; omega, hlt⟩]
      have h4 : t < 18 := by simp only [show T 13 = 18 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 14` is constantly 8 from generation `m` on iff `m ≥ 9`. -/
theorem pop_sharp14 (m : ℕ) : (∀ t, m ≤ t → (run (sq 14) t).card = 8) ↔ 9 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 8 (by omega)
    rw [card_val chk14 8 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 14 ≤ t
    · exact final14 t htT
    · have hlt : t < T 14 + p 14 := by omega
      have h3 : 9 ≤ t := le_trans hm ht
      rw [card_val chk14 t ⟨by simp only [show S 14 = 7 from rfl]; omega, hlt⟩]
      have h4 : t < 9 := by simp only [show T 14 = 9 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 15` is constantly 0 from generation `m` on iff `m ≥ 22`. -/
theorem pop_sharp15 (m : ℕ) : (∀ t, m ≤ t → (run (sq 15) t).card = 0) ↔ 22 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 21 (by omega)
    rw [card_val chk15 21 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 15 ≤ t
    · exact final15 t htT
    · have hlt : t < T 15 + p 15 := by omega
      have h3 : 22 ≤ t := le_trans hm ht
      rw [card_val chk15 t ⟨by simp only [show S 15 = 20 from rfl]; omega, hlt⟩]
      have h4 : t < 22 := by simp only [show T 15 = 22 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 16` is constantly 56 from generation `m` on iff `m ≥ 9`. -/
theorem pop_sharp16 (m : ℕ) : (∀ t, m ≤ t → (run (sq 16) t).card = 56) ↔ 9 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 8 (by omega)
    rw [card_val chk16 8 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 16 ≤ t
    · exact final16 t htT
    · have hlt : t < T 16 + p 16 := by omega
      have h3 : 9 ≤ t := le_trans hm ht
      rw [card_val chk16 t ⟨by simp only [show S 16 = 7 from rfl]; omega, hlt⟩]
      have h4 : t < 11 := by simp only [show T 16 = 11 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 17` is constantly 72 from generation `m` on iff `m ≥ 32`. -/
theorem pop_sharp17 (m : ℕ) : (∀ t, m ≤ t → (run (sq 17) t).card = 72) ↔ 32 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 31 (by omega)
    rw [card_val chk17 31 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 17 ≤ t
    · exact final17 t htT
    · have hlt : t < T 17 + p 17 := by omega
      have h3 : 32 ≤ t := le_trans hm ht
      rw [card_val chk17 t ⟨by simp only [show S 17 = 30 from rfl]; omega, hlt⟩]
      have h4 : t < 33 := by simp only [show T 17 = 33 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 18` is constantly 40 from generation `m` on iff `m ≥ 16`. -/
theorem pop_sharp18 (m : ℕ) : (∀ t, m ≤ t → (run (sq 18) t).card = 40) ↔ 16 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 15 (by omega)
    rw [card_val chk18 15 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 18 ≤ t
    · exact final18 t htT
    · have hlt : t < T 18 + p 18 := by omega
      have h3 : 16 ≤ t := le_trans hm ht
      rw [card_val chk18 t ⟨by simp only [show S 18 = 14 from rfl]; omega, hlt⟩]
      have h4 : t < 17 := by simp only [show T 18 = 17 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 19` is constantly 60 from generation `m` on iff `m ≥ 20`. -/
theorem pop_sharp19 (m : ℕ) : (∀ t, m ≤ t → (run (sq 19) t).card = 60) ↔ 20 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 19 (by omega)
    rw [card_val chk19 19 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 19 ≤ t
    · exact final19 t htT
    · have hlt : t < T 19 + p 19 := by omega
      have h3 : 20 ≤ t := le_trans hm ht
      rw [card_val chk19 t ⟨by simp only [show S 19 = 18 from rfl]; omega, hlt⟩]
      have h4 : t < 20 := by simp only [show T 19 = 20 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 20` is constantly 0 from generation `m` on iff `m ≥ 12`. -/
theorem pop_sharp20 (m : ℕ) : (∀ t, m ≤ t → (run (sq 20) t).card = 0) ↔ 12 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 11 (by omega)
    rw [card_val chk20 11 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 20 ≤ t
    · exact final20 t htT
    · have hlt : t < T 20 + p 20 := by omega
      have h3 : 12 ≤ t := le_trans hm ht
      rw [card_val chk20 t ⟨by simp only [show S 20 = 10 from rfl]; omega, hlt⟩]
      have h4 : t < 12 := by simp only [show T 20 = 12 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 21` is constantly 52 from generation `m` on iff `m ≥ 26`. -/
theorem pop_sharp21 (m : ℕ) : (∀ t, m ≤ t → (run (sq 21) t).card = 52) ↔ 26 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 25 (by omega)
    rw [card_val chk21 25 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 21 ≤ t
    · exact final21 t htT
    · have hlt : t < T 21 + p 21 := by omega
      have h3 : 26 ≤ t := le_trans hm ht
      rw [card_val chk21 t ⟨by simp only [show S 21 = 24 from rfl]; omega, hlt⟩]
      have h4 : t < 26 := by simp only [show T 21 = 26 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 22` is constantly 24 from generation `m` on iff `m ≥ 13`. -/
theorem pop_sharp22 (m : ℕ) : (∀ t, m ≤ t → (run (sq 22) t).card = 24) ↔ 13 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 12 (by omega)
    rw [card_val chk22 12 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 22 ≤ t
    · exact final22 t htT
    · have hlt : t < T 22 + p 22 := by omega
      have h3 : 13 ≤ t := le_trans hm ht
      rw [card_val chk22 t ⟨by simp only [show S 22 = 11 from rfl]; omega, hlt⟩]
      have h4 : t < 13 := by simp only [show T 22 = 13 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 23` is constantly 92 from generation `m` on iff `m ≥ 48`. -/
theorem pop_sharp23 (m : ℕ) : (∀ t, m ≤ t → (run (sq 23) t).card = 92) ↔ 48 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 47 (by omega)
    rw [card_val chk23 47 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 23 ≤ t
    · exact final23 t htT
    · have hlt : t < T 23 + p 23 := by omega
      have h3 : 48 ≤ t := le_trans hm ht
      rw [card_val chk23 t ⟨by simp only [show S 23 = 46 from rfl]; omega, hlt⟩]
      have h4 : t < 48 := by simp only [show T 23 = 48 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 24` is constantly 48 from generation `m` on iff `m ≥ 14`. -/
theorem pop_sharp24 (m : ℕ) : (∀ t, m ≤ t → (run (sq 24) t).card = 48) ↔ 14 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 13 (by omega)
    rw [card_val chk24 13 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 24 ≤ t
    · exact final24 t htT
    · have hlt : t < T 24 + p 24 := by omega
      have h3 : 14 ≤ t := le_trans hm ht
      rw [card_val chk24 t ⟨by simp only [show S 24 = 12 from rfl]; omega, hlt⟩]
      have h4 : t < 15 := by simp only [show T 24 = 15 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 25` is constantly 28 from generation `m` on iff `m ≥ 46`. -/
theorem pop_sharp25 (m : ℕ) : (∀ t, m ≤ t → (run (sq 25) t).card = 28) ↔ 46 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 45 (by omega)
    rw [card_val chk25 45 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 25 ≤ t
    · exact final25 t htT
    · have hlt : t < T 25 + p 25 := by omega
      have h3 : 46 ≤ t := le_trans hm ht
      rw [card_val chk25 t ⟨by simp only [show S 25 = 44 from rfl]; omega, hlt⟩]
      have h4 : t < 46 := by simp only [show T 25 = 46 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 26` is constantly 96 from generation `m` on iff `m ≥ 25`. -/
theorem pop_sharp26 (m : ℕ) : (∀ t, m ≤ t → (run (sq 26) t).card = 96) ↔ 25 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 24 (by omega)
    rw [card_val chk26 24 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 26 ≤ t
    · exact final26 t htT
    · have hlt : t < T 26 + p 26 := by omega
      have h3 : 25 ≤ t := le_trans hm ht
      rw [card_val chk26 t ⟨by simp only [show S 26 = 23 from rfl]; omega, hlt⟩]
      have h4 : t < 26 := by simp only [show T 26 = 26 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 27` is constantly 312 from generation `m` on iff `m ≥ 295`. -/
theorem pop_sharp27 (m : ℕ) : (∀ t, m ≤ t → (run (sq 27) t).card = 312) ↔ 295 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 294 (by omega)
    rw [card_val chk27 294 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 27 ≤ t
    · exact final27 t htT
    · have hlt : t < T 27 + p 27 := by omega
      have h3 : 295 ≤ t := le_trans hm ht
      rw [card_val chk27 t ⟨by simp only [show S 27 = 293 from rfl]; omega, hlt⟩]
      have h4 : t < 295 := by simp only [show T 27 = 295 from rfl] at htT; omega
      interval_cases t <;> rfl

/-- The population of `sq 28` is constantly 40 from generation `m` on iff `m ≥ 45`. -/
theorem pop_sharp28 (m : ℕ) : (∀ t, m ≤ t → (run (sq 28) t).card = 40) ↔ 45 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h1 := h 44 (by omega)
    rw [card_val chk28 44 (by decide)] at h1
    exact absurd h1 (by decide)
  · intro hm t ht
    by_cases htT : T 28 ≤ t
    · exact final28 t htT
    · have hlt : t < T 28 + p 28 := by omega
      have h3 : 45 ≤ t := le_trans hm ht
      rw [card_val chk28 t ⟨by simp only [show S 28 = 43 from rfl]; omega, hlt⟩]
      have h4 : t < 45 := by simp only [show T 28 = 45 from rfl] at htT; omega
      interval_cases t <;> rfl

/-! ## The comments' classification -/

theorem empty1 : ∀ t, T 1 ≤ t → run (sq 1) t = ∅ := by
  intro t ht
  exact Finset.card_eq_zero.mp (final1 t ht)

theorem empty4 : ∀ t, T 4 ≤ t → run (sq 4) t = ∅ := by
  intro t ht
  exact Finset.card_eq_zero.mp (final4 t ht)

theorem empty8 : ∀ t, T 8 ≤ t → run (sq 8) t = ∅ := by
  intro t ht
  exact Finset.card_eq_zero.mp (final8 t ht)

theorem empty12 : ∀ t, T 12 ≤ t → run (sq 12) t = ∅ := by
  intro t ht
  exact Finset.card_eq_zero.mp (final12 t ht)

theorem empty15 : ∀ t, T 15 ≤ t → run (sq 15) t = ∅ := by
  intro t ht
  exact Finset.card_eq_zero.mp (final15 t ht)

theorem empty20 : ∀ t, T 20 ≤ t → run (sq 20) t = ∅ := by
  intro t ht
  exact Finset.card_eq_zero.mp (final20 t ht)

theorem static2 : run (sq 2) (T 2 + 1) = run (sq 2) (T 2) ∧ (run (sq 2) (T 2)).Nonempty := by
  refine ⟨(stabChk_spec (of_chk chk2).1 (of_chk chk2).2.1).1, ?_⟩
  rw [← Finset.card_pos, final2 _ le_rfl]; norm_num

theorem static5 : run (sq 5) (T 5 + 1) = run (sq 5) (T 5) ∧ (run (sq 5) (T 5)).Nonempty := by
  refine ⟨(stabChk_spec (of_chk chk5).1 (of_chk chk5).2.1).1, ?_⟩
  rw [← Finset.card_pos, final5 _ le_rfl]; norm_num

theorem static6 : run (sq 6) (T 6 + 1) = run (sq 6) (T 6) ∧ (run (sq 6) (T 6)).Nonempty := by
  refine ⟨(stabChk_spec (of_chk chk6).1 (of_chk chk6).2.1).1, ?_⟩
  rw [← Finset.card_pos, final6 _ le_rfl]; norm_num

theorem static10 : run (sq 10) (T 10 + 1) = run (sq 10) (T 10) ∧ (run (sq 10) (T 10)).Nonempty := by
  refine ⟨(stabChk_spec (of_chk chk10).1 (of_chk chk10).2.1).1, ?_⟩
  rw [← Finset.card_pos, final10 _ le_rfl]; norm_num

theorem static13 : run (sq 13) (T 13 + 1) = run (sq 13) (T 13) ∧ (run (sq 13) (T 13)).Nonempty := by
  refine ⟨(stabChk_spec (of_chk chk13).1 (of_chk chk13).2.1).1, ?_⟩
  rw [← Finset.card_pos, final13 _ le_rfl]; norm_num

theorem static14 : run (sq 14) (T 14 + 1) = run (sq 14) (T 14) ∧ (run (sq 14) (T 14)).Nonempty := by
  refine ⟨(stabChk_spec (of_chk chk14).1 (of_chk chk14).2.1).1, ?_⟩
  rw [← Finset.card_pos, final14 _ le_rfl]; norm_num

theorem static16 : run (sq 16) (T 16 + 1) = run (sq 16) (T 16) ∧ (run (sq 16) (T 16)).Nonempty := by
  refine ⟨(stabChk_spec (of_chk chk16).1 (of_chk chk16).2.1).1, ?_⟩
  rw [← Finset.card_pos, final16 _ le_rfl]; norm_num

theorem static18 : run (sq 18) (T 18 + 1) = run (sq 18) (T 18) ∧ (run (sq 18) (T 18)).Nonempty := by
  refine ⟨(stabChk_spec (of_chk chk18).1 (of_chk chk18).2.1).1, ?_⟩
  rw [← Finset.card_pos, final18 _ le_rfl]; norm_num

theorem static22 : run (sq 22) (T 22 + 1) = run (sq 22) (T 22) ∧ (run (sq 22) (T 22)).Nonempty := by
  refine ⟨(stabChk_spec (of_chk chk22).1 (of_chk chk22).2.1).1, ?_⟩
  rw [← Finset.card_pos, final22 _ le_rfl]; norm_num

theorem static24 : run (sq 24) (T 24 + 1) = run (sq 24) (T 24) ∧ (run (sq 24) (T 24)).Nonempty := by
  refine ⟨(stabChk_spec (of_chk chk24).1 (of_chk chk24).2.1).1, ?_⟩
  rw [← Finset.card_pos, final24 _ le_rfl]; norm_num

theorem static26 : run (sq 26) (T 26 + 1) = run (sq 26) (T 26) ∧ (run (sq 26) (T 26)).Nonempty := by
  refine ⟨(stabChk_spec (of_chk chk26).1 (of_chk chk26).2.1).1, ?_⟩
  rw [← Finset.card_pos, final26 _ le_rfl]; norm_num

theorem static28 : run (sq 28) (T 28 + 1) = run (sq 28) (T 28) ∧ (run (sq 28) (T 28)).Nonempty := by
  refine ⟨(stabChk_spec (of_chk chk28).1 (of_chk chk28).2.1).1, ?_⟩
  rw [← Finset.card_pos, final28 _ le_rfl]; norm_num

theorem loop3 : run (sq 3) (T 3 + 2) = run (sq 3) (T 3) ∧
    run (sq 3) (T 3 + 1) ≠ run (sq 3) (T 3) :=
  ⟨(stabChk_spec (of_chk chk3).1 (of_chk chk3).2.1).1,
    (stabChk_spec (of_chk chk3).1 (of_chk chk3).2.1).2.1 1 (by norm_num) (by decide)⟩

theorem loop7 : run (sq 7) (T 7 + 2) = run (sq 7) (T 7) ∧
    run (sq 7) (T 7 + 1) ≠ run (sq 7) (T 7) :=
  ⟨(stabChk_spec (of_chk chk7).1 (of_chk chk7).2.1).1,
    (stabChk_spec (of_chk chk7).1 (of_chk chk7).2.1).2.1 1 (by norm_num) (by decide)⟩

theorem loop9 : run (sq 9) (T 9 + 2) = run (sq 9) (T 9) ∧
    run (sq 9) (T 9 + 1) ≠ run (sq 9) (T 9) :=
  ⟨(stabChk_spec (of_chk chk9).1 (of_chk chk9).2.1).1,
    (stabChk_spec (of_chk chk9).1 (of_chk chk9).2.1).2.1 1 (by norm_num) (by decide)⟩

theorem loop11 : run (sq 11) (T 11 + 2) = run (sq 11) (T 11) ∧
    run (sq 11) (T 11 + 1) ≠ run (sq 11) (T 11) :=
  ⟨(stabChk_spec (of_chk chk11).1 (of_chk chk11).2.1).1,
    (stabChk_spec (of_chk chk11).1 (of_chk chk11).2.1).2.1 1 (by norm_num) (by decide)⟩

theorem loop17 : run (sq 17) (T 17 + 2) = run (sq 17) (T 17) ∧
    run (sq 17) (T 17 + 1) ≠ run (sq 17) (T 17) :=
  ⟨(stabChk_spec (of_chk chk17).1 (of_chk chk17).2.1).1,
    (stabChk_spec (of_chk chk17).1 (of_chk chk17).2.1).2.1 1 (by norm_num) (by decide)⟩

theorem loop19 : run (sq 19) (T 19 + 2) = run (sq 19) (T 19) ∧
    run (sq 19) (T 19 + 1) ≠ run (sq 19) (T 19) :=
  ⟨(stabChk_spec (of_chk chk19).1 (of_chk chk19).2.1).1,
    (stabChk_spec (of_chk chk19).1 (of_chk chk19).2.1).2.1 1 (by norm_num) (by decide)⟩

theorem loop21 : run (sq 21) (T 21 + 2) = run (sq 21) (T 21) ∧
    run (sq 21) (T 21 + 1) ≠ run (sq 21) (T 21) :=
  ⟨(stabChk_spec (of_chk chk21).1 (of_chk chk21).2.1).1,
    (stabChk_spec (of_chk chk21).1 (of_chk chk21).2.1).2.1 1 (by norm_num) (by decide)⟩

theorem loop23 : run (sq 23) (T 23 + 2) = run (sq 23) (T 23) ∧
    run (sq 23) (T 23 + 1) ≠ run (sq 23) (T 23) :=
  ⟨(stabChk_spec (of_chk chk23).1 (of_chk chk23).2.1).1,
    (stabChk_spec (of_chk chk23).1 (of_chk chk23).2.1).2.1 1 (by norm_num) (by decide)⟩

theorem loop25 : run (sq 25) (T 25 + 2) = run (sq 25) (T 25) ∧
    run (sq 25) (T 25 + 1) ≠ run (sq 25) (T 25) :=
  ⟨(stabChk_spec (of_chk chk25).1 (of_chk chk25).2.1).1,
    (stabChk_spec (of_chk chk25).1 (of_chk chk25).2.1).2.1 1 (by norm_num) (by decide)⟩

theorem loop27 : run (sq 27) (T 27 + 2) = run (sq 27) (T 27) ∧
    run (sq 27) (T 27 + 1) ≠ run (sq 27) (T 27) :=
  ⟨(stabChk_spec (of_chk chk27).1 (of_chk chk27).2.1).1,
    (stabChk_spec (of_chk chk27).1 (of_chk chk27).2.1).2.1 1 (by norm_num) (by decide)⟩

/-- Correction to the comment: `n = 27` is not a static state; it ends in an exact period-2 loop
(eight traffic lights among the debris), with constant population 312. -/
theorem not_static27 : ∀ T', ¬ Stab (sq 27) T' 1 := by
  intro T' h
  have := (fate chk27).2.2 T' 1 h
  exact absurd this (by decide)

/-! ## `n = 29` -/

theorem sq29_card (t : ℕ) (ht : 154 ≤ t) :
    (run (sq 29) t).card = if t % 2 = 0 then 128 else 120 := by
  rw [card_eq chk29 t ht]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have h' : (t - T 29) % 2 = 0 := by simp only [show T 29 = 154 from rfl]; omega
    simp only [show p 29 = 2 from rfl, h', h]; rfl
  · have h' : (t - T 29) % 2 = 1 := by simp only [show T 29 = 154 from rfl]; omega
    simp only [show p 29 = 2 from rfl, h', h]; rfl

theorem sq29_even : ∀ t, 154 ≤ t → t % 2 = 0 → (run (sq 29) t).card = 128 := by
  intro t ht he; rw [sq29_card t ht, if_pos he]

theorem sq29_odd : ∀ t, 154 ≤ t → t % 2 = 1 → (run (sq 29) t).card = 120 := by
  intro t ht ho; rw [sq29_card t ht, if_neg (by omega)]

/-- Sharpness: generation 153 (odd) does not have 120 cells, generation 152 (even) does not have 128. -/
theorem sq29_153 : (run (sq 29) 153).card = 136 := card_val chk29 153 (by decide)
theorem sq29_152 : (run (sq 29) 152).card = 152 := card_val chk29 152 (by decide)

theorem sq29_fate : Stab (sq 29) 154 2 ∧ (∀ T' q, Stab (sq 29) T' q → 154 ≤ T') ∧
    (∀ T' q, Stab (sq 29) T' q → 2 ≤ q) := fate chk29

/-! ## EXAMPLE: the 5 × 5 square -/

theorem example5 : run (sq 5) 12 = run (sq 5) 11 ∧ (run (sq 5) 11).card = 24 ∧
    ∀ T' q, Stab (sq 5) T' q → 11 ≤ T' :=
  ⟨(stabChk_spec (of_chk chk5).1 (of_chk chk5).2.1).1, final5 11 le_rfl, (fate chk5).2.1⟩

end OeisA099733
