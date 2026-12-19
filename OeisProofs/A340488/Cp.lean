import OeisProofs.A340488.Bits

/-!
# OEIS A340488: the count profile `Cp` and the excursion increments

`Cp k w` (`w < 2 ^ k`) is the number of departures from `w` at the end of the first block
(time `lenQ k`, when the walk is back at `0` and about to visit `2 ^ k` for the first time).
Closed form: with `u = min w (2^k - 1 - w)`, `Cp k w = 2^k` if `u = 0`, else
`2^k - 2^⌊log₂ u⌋` (see `Cp_low`, `Cp_mid`, `Cp_symm`).
-/

namespace OeisA340488

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- The departure profile at the end of block `k`. -/
def Cp : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 2
  | k + 2, w =>
    if (if w < 2 ^ (k + 1) then w else 2 ^ (k + 2) - 1 - w) < 2 ^ k then
      2 ^ (k + 1) + Cp (k + 1) (if w < 2 ^ (k + 1) then w else 2 ^ (k + 2) - 1 - w)
    else 3 * 2 ^ k

theorem Cp_low (k w : ℕ) (hw : w < 2 ^ k) : Cp (k + 2) w = 2 ^ (k + 1) + Cp (k + 1) w := by
  have h1 : w < 2 ^ (k + 1) := by rw [pow_succ]; omega
  simp only [Cp, h1, ite_true, hw]

theorem Cp_mid (k w : ℕ) (h1 : 2 ^ k ≤ w) (h2 : w < 2 ^ (k + 1)) : Cp (k + 2) w = 3 * 2 ^ k := by
  have : ¬ w < 2 ^ k := by omega
  simp only [Cp, h2, ite_true, this, ite_false]

theorem Cp_symm (k w : ℕ) (hw : w < 2 ^ (k + 1)) :
    Cp (k + 1) (2 ^ (k + 1) - 1 - w) = Cp (k + 1) w := by
  rcases k with _ | k
  · rfl
  · have e : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    unfold Cp
    by_cases h : w < 2 ^ (k + 1)
    · have h' : ¬ (2 ^ (k + 2) - 1 - w < 2 ^ (k + 1)) := by
        have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        omega
      have h3 : 2 ^ (k + 2) - 1 - (2 ^ (k + 2) - 1 - w) = w := by
        have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        omega
      simp only [h, h', ite_true, ite_false, h3]
    · have h' : 2 ^ (k + 2) - 1 - w < 2 ^ (k + 1) := by
        have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        omega
      simp only [h, h', ite_true, ite_false]

theorem Cp_hi (k y : ℕ) (hy : y < 2 ^ k) : Cp (k + 1) (2 ^ k + y) = Cp (k + 1) (2 ^ k - 1 - y) := by
  have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [← Cp_symm k (2 ^ k + y) (by omega)]
  congr 1
  omega

theorem Cp_zero (k : ℕ) : Cp k 0 = 2 ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [Cp_low k 0 (by positivity), ih (k + 1) (by omega)]
      ring

theorem Cp_le (k w : ℕ) (hw : w < 2 ^ k) : Cp k w ≤ 2 ^ k := by
  induction k using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    match k with
    | 0 => simp [Cp]
    | 1 => simp [Cp]
    | k + 2 =>
      have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      by_cases h1 : w < 2 ^ (k + 1)
      · by_cases h0 : w < 2 ^ k
        · rw [Cp_low k w h0]
          have := ih (k + 1) (by omega) w h1
          omega
        · rw [Cp_mid k w (by omega) h1]; omega
      · rw [← Cp_symm (k + 1) w hw]
        have hu : 2 ^ (k + 1 + 1) - 1 - w < 2 ^ (k + 1) := by
          have : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
          omega
        by_cases h0 : 2 ^ (k + 1 + 1) - 1 - w < 2 ^ k
        · rw [Cp_low k _ h0]
          have := ih (k + 1) (by omega) _ hu
          omega
        · rw [Cp_mid k _ (by omega) hu]; omega

theorem Cp_ge (k w : ℕ) (hw : w < 2 ^ (k + 1)) : 2 ^ k ≤ Cp (k + 1) w := by
  induction k generalizing w with
  | zero => simp [Cp]
  | succ k ih =>
    have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have e2 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
    by_cases h1 : w < 2 ^ (k + 1)
    · by_cases h0 : w < 2 ^ k
      · rw [Cp_low k w h0]; omega
      · rw [Cp_mid k w (by omega) h1]; omega
    · rw [← Cp_symm (k + 1) w hw]
      have hu : 2 ^ (k + 1 + 1) - 1 - w < 2 ^ (k + 1) := by omega
      by_cases h0 : 2 ^ (k + 1 + 1) - 1 - w < 2 ^ k
      · rw [Cp_low k _ h0]; omega
      · rw [Cp_mid k _ (by omega) hu]; omega

/-- For `k ≥ 2` the profile is at least `3 · 2 ^ (k - 2)`. -/
theorem Cp_ge_three (k w : ℕ) (hw : w < 2 ^ (k + 2)) : 3 * 2 ^ k ≤ Cp (k + 2) w := by
  have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  by_cases h1 : w < 2 ^ (k + 1)
  · by_cases h0 : w < 2 ^ k
    · rw [Cp_low k w h0]; have := Cp_ge k w h1; omega
    · rw [Cp_mid k w (by omega) h1]
  · rw [← Cp_symm (k + 1) w hw]
    have hu : 2 ^ (k + 1 + 1) - 1 - w < 2 ^ (k + 1) := by
      have : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
      omega
    by_cases h0 : 2 ^ (k + 1 + 1) - 1 - w < 2 ^ k
    · rw [Cp_low k _ h0]; have := Cp_ge k _ hu; omega
    · rw [Cp_mid k _ (by omega) hu]

/-! ## Increments of an excursion -/

/-- Increments (relative to the base `L`) of an interior excursion of type `τ`. -/
def dI (τ : ℕ) (a b : Bool) (x : ℕ) : ℕ :=
  if a then 2 ^ τ else if b then Cp (τ + 1) (2 ^ τ + x) else Cp (τ + 1) x + if x = 0 then 1 else 0

/-- Increments after a series of inner excursions of type `τ` (= `dI` without the final exit). -/
def dR (τ : ℕ) (a b : Bool) (x : ℕ) : ℕ :=
  if a then 2 ^ τ else if b then Cp (τ + 1) (2 ^ τ + x) else Cp (τ + 1) x

/-- The profile at the start of a series of inner excursions of type `τ`. -/
def rho : ℕ → Bool → Bool → ℕ → ℕ
  | 0, a, _, _ => if a then 1 else 2
  | τ + 1, a, _, x => if a = decide (2 ^ τ ≤ x) then Cp (τ + 1) x + (if x = 0 then 1 else 0)
      else 2 ^ τ

theorem dI_eq_dR (τ : ℕ) (a b : Bool) (x : ℕ) :
    dI τ a b x = dR τ a b x + if a = false ∧ b = false ∧ x = 0 then 1 else 0 := by
  cases a <;> cases b <;> by_cases hx : x = 0 <;> simp [dI, dR, hx]

theorem rho_zero_eq_dR (a b : Bool) (x : ℕ) (hx : x < 2 ^ 0) : rho 0 a b x = dR 0 a b x := by
  have : x = 0 := by simpa using hx
  subst this
  cases a <;> cases b <;> simp [rho, dR, Cp]

/-- `rho (τ+1)` in the coordinates of the first inner series. -/
theorem rho_succ_hb (τ : ℕ) (a b : Bool) (y : ℕ) (hy : y < 2 ^ τ) :
    rho (τ + 1) a b (hb a τ ^^^ y) =
      if a then Cp (τ + 1) (2 ^ τ + y) else Cp (τ + 1) y + if y = 0 then 1 else 0 := by
  rw [hb_xor_eq_add a hy]
  cases a
  · simp [rho, show ¬ 2 ^ τ ≤ y by omega]
  · have : 2 ^ τ + y ≠ 0 := by positivity
    simp [rho, this]

/-- (B1) -/
theorem rho_step (τ : ℕ) (a b : Bool) (y : ℕ) (hy : y < 2 ^ τ) :
    (if a then Cp (τ + 1) (2 ^ τ + y) else Cp (τ + 1) y + if y = 0 then 1 else 0) =
      2 ^ τ + rho τ a b y := by
  rcases τ with _ | τ
  · have : y = 0 := by simpa using hy
    subst this
    cases a <;> simp [rho, Cp]
  · have e1 : 2 ^ (τ + 1) = 2 * 2 ^ τ := by ring
    cases a
    · simp only [Bool.false_eq_true, ite_false, rho]
      by_cases h0 : y < 2 ^ τ
      · rw [Cp_low τ y h0]
        simp [show ¬ 2 ^ τ ≤ y by omega]
        omega
      · rw [Cp_mid τ y (by omega) hy]
        simp [show 2 ^ τ ≤ y by omega, show y ≠ 0 by have := Nat.one_le_two_pow (n := τ); omega]
        omega
    · simp only [ite_true, rho]
      rw [Cp_hi (τ + 1) y hy]
      by_cases h0 : 2 ^ τ ≤ y
      · rw [Cp_low τ _ (by omega)]
        have hy0 : y ≠ 0 := by have := Nat.one_le_two_pow (n := τ); omega
        simp only [decide_eq_true h0, ite_true, hy0, ite_false, Nat.add_zero]
        rw [← Cp_symm τ y hy]
      · rw [Cp_mid τ _ (by omega) (by omega)]
        simp [h0]
        omega

theorem rho_hb (τ : ℕ) (a b : Bool) (y : ℕ) (hy : y < 2 ^ τ) :
    rho (τ + 1) a b (hb a τ ^^^ y) = 2 ^ τ + rho τ a b y := by
  rw [rho_succ_hb τ a b y hy, rho_step τ a b y hy]

/-- (A1) -/
theorem dI_eq_rho (τ : ℕ) (a h b : Bool) (y : ℕ) (hy : y < 2 ^ τ) :
    dI τ (a ^^ h) h y = rho (τ + 1) a b (hb h τ ^^^ y) := by
  rw [hb_xor_eq_add h hy]
  cases a <;> cases h
  · simp [dI, rho, show ¬ 2 ^ τ ≤ y by omega]
  · simp [dI, rho]
  · simp [dI, rho, show ¬ 2 ^ τ ≤ y by omega]
  · have : 2 ^ τ + y ≠ 0 := by positivity
    simp [dI, rho, this]

/-- (B2) -/
theorem rho_hb_not (τ : ℕ) (a b : Bool) (y : ℕ) (hy : y < 2 ^ τ) :
    rho (τ + 1) a b (hb (!a) τ ^^^ y) = 2 ^ τ := by
  rw [hb_xor_eq_add _ hy]
  cases a
  · simp [rho]
  · simp [rho, show ¬ 2 ^ τ ≤ y by omega]

/-- (B3) -/
theorem dR_rho (τ : ℕ) (a c : Bool) (y : ℕ) (hy : y < 2 ^ τ) :
    2 ^ τ + dR τ false a y + (if a = false ∧ y = 0 then 1 else 0) =
      2 ^ (τ + 1) + rho τ a c y := by
  have := rho_step τ a c y hy
  rw [pow_succ]
  cases a <;> simp [dR] at this ⊢ <;> omega

/-- (B3') -/
theorem dI_rho (τ : ℕ) (a c : Bool) (y : ℕ) (hy : y < 2 ^ τ) :
    2 ^ τ + dI τ false a y = 2 ^ (τ + 1) + rho τ a c y := by
  rw [← dR_rho τ a c y hy, dI_eq_dR]
  cases a <;> simp <;> omega

/-- (B4) -/
theorem dR_succ (τ : ℕ) (b h : Bool) (y : ℕ) (hy : y < 2 ^ τ) :
    2 ^ (τ + 1) + dR τ (b ^^ h) h y = dR (τ + 1) false b (hb h τ ^^^ y) := by
  rw [hb_xor_eq_add h hy]
  have e1 : 2 ^ (τ + 1) = 2 * 2 ^ τ := by ring
  cases b <;> cases h
  · simp [dR]; rw [Cp_low τ y hy]
  · simp [dR]; rw [Cp_mid τ _ (by omega) (by omega)]; omega
  · simp [dR]
    rw [Cp_hi (τ + 1) _ (by omega), Cp_mid τ _ (by omega) (by omega)]; omega
  · simp [dR]
    rw [show 2 ^ (τ + 1) + (2 ^ τ + y) = 2 ^ (τ + 1) + (2 ^ τ + y) from rfl,
      Cp_hi (τ + 1) _ (by omega), Cp_low τ _ (by omega), Cp_hi τ y hy]
    congr 2
    omega

/-- (Q2) the final profile of a block. -/
theorem dR_block (j : ℕ) (a b : Bool) (x : ℕ) (hx : x < 2 ^ (j + 1)) :
    2 ^ (j + 2) + dR (j + 1) a b x = Cp (j + 3) (hb (a ^^ b) (j + 2) ^^^ (hb b (j + 1) ^^^ x)) := by
  have hx2 : hb b (j + 1) ^^^ x < 2 ^ (j + 2) := hb_xor_lt b hx
  rw [hb_xor_eq_add _ hx2, hb_xor_eq_add b hx]
  have e1 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
  have e2 : 2 ^ (j + 3) = 2 * 2 ^ (j + 2) := by ring
  cases a <;> cases b
  · simp [dR]; rw [Cp_low (j + 1) x hx]
  · simp [dR]
    rw [Cp_hi (j + 2) _ (by omega), Cp_low (j + 1) _ (by omega), Cp_hi (j + 1) x hx]
    congr 2
    omega
  · simp [dR]
    rw [Cp_hi (j + 2) _ (by omega), Cp_mid (j + 1) _ (by omega) (by omega)]; omega
  · simp [dR]
    rw [Cp_mid (j + 1) _ (by omega) (by omega)]; omega

theorem rho_le (τ : ℕ) (a b : Bool) (x : ℕ) (hx : x < 2 ^ τ) :
    rho τ a b x ≤ rho τ false false 0 := by
  rcases τ with _ | τ
  · cases a <;> simp [rho]
  · have h1 := Cp_le (τ + 1) x hx
    have h2 := Cp_zero (τ + 1)
    have e1 : 2 ^ (τ + 1) = 2 * 2 ^ τ := by ring
    simp only [rho]
    have : decide (2 ^ τ ≤ 0) = false := by simp
    rw [this]
    simp only [ite_true]
    split_ifs <;> omega

end OeisA340488
