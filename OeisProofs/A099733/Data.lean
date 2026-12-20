import OeisProofs.A099733.Fast
import OeisProofs.Life.Period

/-! Data and generic lemmas for A099733 (main statements in `Main.lean`). -/

namespace OeisA099733

open Life OeisA099733.Fast

/-- The cells of the solid `n × n` square. -/
def sqL (n : ℕ) : List C :=
  (List.range n).flatMap fun x => (List.range n).map fun y => ((x : ℤ), (y : ℤ))

/-- The solid `n × n` square. -/
def sq (n : ℕ) : Finset C := (sqL n).toFinset

/-- The DATA of the OEIS entry, `a(1..28)`. -/
def DATA : List ℕ := [0, 4, 12, 0, 24, 8, 12, 0, 52, 8, 12, 0, 4, 8, 0, 56, 72, 40, 60, 0, 52, 24,
  92, 48, 28, 96, 312, 40]

/-- Pre-period `T n` and period `p n` (data from simulation; checked below). -/
def T : ℕ → ℕ
  | 1 => 1
  | 2 => 0
  | 3 => 5
  | 4 => 4
  | 5 => 11
  | 6 => 5
  | 7 => 5
  | 8 => 6
  | 9 => 16
  | 10 => 17
  | 11 => 32
  | 12 => 9
  | 13 => 18
  | 14 => 9
  | 15 => 22
  | 16 => 11
  | 17 => 33
  | 18 => 17
  | 19 => 20
  | 20 => 12
  | 21 => 26
  | 22 => 13
  | 23 => 48
  | 24 => 15
  | 25 => 46
  | 26 => 26
  | 27 => 295
  | 28 => 45
  | 29 => 154
  | _ => 0

def p : ℕ → ℕ
  | 3 => 2
  | 7 => 2
  | 9 => 2
  | 11 => 2
  | 17 => 2
  | 19 => 2
  | 21 => 2
  | 23 => 2
  | 25 => 2
  | 27 => 2
  | 29 => 2
  | _ => 1

/-- Start index of the population check. -/
def S : ℕ → ℕ
  | 3 => 3
  | 4 => 2
  | 5 => 8
  | 6 => 3
  | 7 => 3
  | 8 => 4
  | 9 => 14
  | 10 => 15
  | 11 => 30
  | 12 => 7
  | 13 => 16
  | 14 => 7
  | 15 => 20
  | 16 => 7
  | 17 => 30
  | 18 => 14
  | 19 => 18
  | 20 => 10
  | 21 => 24
  | 22 => 11
  | 23 => 46
  | 24 => 12
  | 25 => 44
  | 26 => 23
  | 27 => 293
  | 28 => 43
  | 29 => 152
  | _ => 0

/-- Populations at generations `S n, …, T n + p n - 1`. -/
def POPS : ℕ → List ℕ
  | 1 => [1, 0]
  | 2 => [4]
  | 3 => [12, 20, 12, 12]
  | 4 => [20, 8, 0]
  | 5 => [56, 20, 24, 24]
  | 6 => [24, 16, 8]
  | 7 => [32, 28, 12, 12]
  | 8 => [40, 8, 0]
  | 9 => [52, 84, 52, 52]
  | 10 => [32, 24, 8]
  | 11 => [36, 28, 12, 12]
  | 12 => [48, 16, 0]
  | 13 => [28, 20, 4]
  | 14 => [80, 32, 8]
  | 15 => [24, 8, 0]
  | 16 => [112, 104, 56, 56, 56]
  | 17 => [112, 84, 72, 72, 72]
  | 18 => [72, 56, 40, 40]
  | 19 => [60, 92, 60, 60]
  | 20 => [152, 56, 0]
  | 21 => [52, 84, 52, 52]
  | 22 => [88, 32, 24]
  | 23 => [92, 84, 92, 92]
  | 24 => [104, 56, 48, 48]
  | 25 => [52, 44, 28, 28]
  | 26 => [96, 88, 96, 96]
  | 27 => [336, 328, 312, 312]
  | 28 => [96, 72, 40]
  | 29 => [152, 136, 128, 120]
  | _ => []

theorem rep_sq (n : ℕ) (h1 : inside (sqL n) = true) (h2 : valid (enc (sqL n)) = true) :
    Rep (sq n) (enc (sqL n)) := rep_enc h1 h2

/-- The population check from generation `S n` on. -/
def popChk (n : ℕ) : Bool :=
  match go (S n) (enc (sqL n)) with
  | none => false
  | some A => goC (POPS n) A

/-- The kernel check for one `n`. -/
def CHK (n : ℕ) : Bool :=
  inside (sqL n) && valid (enc (sqL n)) && stabChk (T n) (p n) (enc (sqL n)) &&
    popChk n && (POPS n).length + S n == T n + p n && decide (S n ≤ T n)

theorem of_chk {n : ℕ} (h : CHK n = true) :
    Rep (sq n) (enc (sqL n)) ∧ stabChk (T n) (p n) (enc (sqL n)) = true ∧
      popChk n = true ∧ (POPS n).length + S n = T n + p n ∧ S n ≤ T n := by
  simp only [CHK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨rep_sq n h.1.1.1.1.1 h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem p_pos (n : ℕ) : 0 < p n := by
  unfold p; split <;> norm_num

/-- The exact fate of `sq n`, from a successful check. -/
theorem fate {n : ℕ} (h : CHK n = true) :
    Stab (sq n) (T n) (p n) ∧ (∀ T' q, Stab (sq n) T' q → T n ≤ T') ∧
      (∀ T' q, Stab (sq n) T' q → p n ≤ q) := by
  obtain ⟨h0, hc, -, -⟩ := of_chk h
  obtain ⟨e, hq, hpre⟩ := stabChk_spec h0 hc
  exact ⟨stab_of_eq (p_pos n) e, stab_least_time (p_pos n) e hpre, stab_least_period e hq⟩

theorem card_val {n : ℕ} (h : CHK n = true) (i : ℕ) (hi : S n ≤ i ∧ i < T n + p n) :
    (run (sq n) i).card = (POPS n).getD (i - S n) 0 := by
  obtain ⟨h0, -, hg, hl, -⟩ := of_chk h
  unfold popChk at hg
  rcases hA : go (S n) (enc (sqL n)) with _ | A
  · rw [hA] at hg; exact absurd hg (by simp)
  rw [hA] at hg
  have rA := go_rep (S n) h0 hA
  rw [show i = S n + (i - S n) by omega, run_add, Nat.add_sub_cancel_left]
  exact chk_val rA hg (i - S n) (by omega)

theorem card_eq {n : ℕ} (h : CHK n = true) (t : ℕ) (ht : T n ≤ t) :
    (run (sq n) t).card = (POPS n).getD (T n - S n + (t - T n) % p n) 0 := by
  obtain ⟨h0, hc, -, -, hS⟩ := of_chk h
  rw [(stab_of_eq (p_pos n) (stabChk_spec h0 hc).1).card_mod t ht]
  rw [card_val h _ ⟨by omega, by have := Nat.mod_lt (t - T n) (p_pos n); omega⟩]
  congr 1; omega

end OeisA099733
