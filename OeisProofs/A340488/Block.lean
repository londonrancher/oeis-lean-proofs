import OeisProofs.A340488.Excursion

/-!
# OEIS A340488: blocks

`QSpec k`: started at a vertex `o` whose block `o ^^^ [0, 2 ^ k)` is unvisited, the walk returns
to `o` after `lenQ k` steps, having stayed in the block, with departure counts
`Cp k w` at `o ^^^ w`; and whenever it is at `o`, no vertex of the block has more departures
than `o`.

Block `k + 1` = block `k` at `o` + one step + block `k` at `o ^^^ 2 ^ k` + one step + phase C.
Phase C is empty for `k = 0`, four explicit steps for `k = 1`, and for `k = j + 2` a series
of type `j + 1`, one step, an excursion of type `j` and a series of type `j + 1`.
-/

namespace OeisA340488

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

/-- Length of phase C of block `k + 1`. -/
def lenC : ℕ → ℕ
  | 0 => 0
  | 1 => 4
  | j + 2 => lenR (j + 1) + 1 + lenI j + lenR (j + 1)

/-- Length of block `k`. -/
def lenQ : ℕ → ℕ
  | 0 => 1
  | k + 1 => lenQ k + 1 + lenQ k + 1 + lenC k

def QSpec (k : ℕ) : Prop :=
  ∀ (o t : ℕ), pos t = o → (∀ w, w < 2 ^ k → dep t (o ^^^ w) = 0) →
    pos (t + lenQ k) = o ∧
    (∀ w, w < 2 ^ k → dep (t + lenQ k) (o ^^^ w) = Cp k w) ∧
    (∀ n, n < lenQ k → pos (t + n) ^^^ o < 2 ^ k) ∧
    (∀ n, n ≤ lenQ k → pos (t + n) = o → ∀ w, w < 2 ^ k → dep (t + n) (o ^^^ w) ≤ dep (t + n) o)

def PhaseC (k : ℕ) : Prop :=
  ∀ (o T : ℕ), pos T = o →
    (∀ h y, y < 2 ^ k → dep T (o ^^^ (hb h k ^^^ y)) = Cp k y + if y = 0 then 1 else 0) →
    pos (T + lenC k) = o ∧
    (∀ w, w < 2 ^ (k + 1) → dep (T + lenC k) (o ^^^ w) = Cp (k + 1) w) ∧
    (∀ m, m < lenC k → pos (T + m) ^^^ o < 2 ^ (k + 1)) ∧
    (∀ m, m ≤ lenC k → pos (T + m) = o →
      ∀ w, w < 2 ^ (k + 1) → dep (T + m) (o ^^^ w) ≤ dep (T + m) o)

theorem xor_xor_cancel_right' (o w : ℕ) : (o ^^^ w) ^^^ o = w := by
  rw [Nat.xor_comm, xor_cancel_left']

theorem frozenB {t n o v k : ℕ} (hpos : ∀ i, i < n → pos (t + i) ^^^ o < 2 ^ k)
    (hv : 2 ^ k ≤ v ^^^ o) : dep (t + n) v = dep t v := by
  apply dep_frame
  intro i hi h
  have := hpos i hi
  rw [h] at this
  omega

theorem Q_zero : QSpec 0 := by
  intro o t hp hd
  have d0 : dep t o = 0 := by simpa using hd 0 (by norm_num)
  have p1 : pos (t + 1) = o := by rw [pos_succ, hp, d0, Nat.xor_zero]
  refine ⟨p1, ?_, ?_, ?_⟩
  · intro w hw
    obtain rfl : w = 0 := by simpa using hw
    rw [show lenQ 0 = 1 from rfl, dep_succ, hp]
    simp [d0, Cp]
  · intro n hn
    obtain rfl : n = 0 := by simpa [lenQ] using hn
    simp [hp]
  · intro n hn _ w hw
    obtain rfl : w = 0 := by simpa using hw
    simp

/-- Block `k + 1` from block `k` and phase C. -/
theorem Q_succ_of (k : ℕ) (hQ : QSpec k) (hC : PhaseC k) : QSpec (k + 1) := by
  intro o t hp hd
  have hK := two_pow_pos' k
  have eK : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := two_pow_succ' k
  -- phase A
  obtain ⟨pA, dA, rA, SA⟩ := hQ o t hp (fun w hw => hd w (by omega))
  have dA0 : dep (t + lenQ k) o = 2 ^ k := by
    have := dA 0 hK; rw [Nat.xor_zero, Cp_zero] at this; exact this
  have pA1 : pos (t + lenQ k + 1) = o ^^^ 2 ^ k := by rw [pos_succ, pA, dA0]
  -- phase B
  have hne : ∀ w, w < 2 ^ k → o ≠ o ^^^ 2 ^ k ^^^ w := by
    intro w hw e
    have := congrArg (fun z => z ^^^ o) e
    simp only [Nat.xor_self] at this
    have h2 : (o ^^^ 2 ^ k ^^^ w) ^^^ o = 2 ^ k ^^^ w := by xor_ac
    rw [h2, ← two_pow_add_eq_xor hw] at this
    omega
  have preB : ∀ w, w < 2 ^ k → dep (t + lenQ k + 1) (o ^^^ 2 ^ k ^^^ w) = 0 := by
    intro w hw
    rw [dep_succ, pA, ite_eq_right_iff.mpr (fun h' => absurd h' (hne w hw))]
    have h2 : (o ^^^ 2 ^ k ^^^ w) ^^^ o = 2 ^ k ^^^ w := by xor_ac
    rw [frozenB rA (by rw [h2, ← two_pow_add_eq_xor hw]; omega), Nat.add_zero, Nat.xor_assoc]
    exact hd _ (by rw [← two_pow_add_eq_xor hw]; omega)
  obtain ⟨pB, dB, rB, SB⟩ := hQ (o ^^^ 2 ^ k) (t + lenQ k + 1) pA1 preB
  have dB0 : dep (t + lenQ k + 1 + lenQ k) (o ^^^ 2 ^ k) = 2 ^ k := by
    have := dB 0 hK; rw [Nat.xor_zero, Cp_zero] at this; exact this
  have pB1 : pos (t + lenQ k + 1 + lenQ k + 1) = o := by
    rw [pos_succ, pB, dB0, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  -- positions during phases A and B
  have rAB : ∀ n, n < lenQ k + 1 + lenQ k + 1 → pos (t + n) ^^^ o < 2 ^ (k + 1) := by
    intro n hn
    by_cases c1 : n < lenQ k
    · have := rA n c1; omega
    by_cases c2 : n = lenQ k
    · subst c2; rw [pA, Nat.xor_self]; positivity
    · have hB : pos (t + n) ^^^ (o ^^^ 2 ^ k) < 2 ^ k := by
        by_cases c3 : n - (lenQ k + 1) < lenQ k
        · have := rB (n - (lenQ k + 1)) c3
          rwa [show t + lenQ k + 1 + (n - (lenQ k + 1)) = t + n by omega] at this
        · rw [show t + n = t + lenQ k + 1 + lenQ k by omega, pB, Nat.xor_self]; exact hK
      have h2 : pos (t + n) ^^^ o = 2 ^ k ^^^ (pos (t + n) ^^^ (o ^^^ 2 ^ k)) := by xor_ac
      rw [h2, ← two_pow_add_eq_xor hB]
      omega
  -- the state at the start of phase C
  have dT : ∀ h y, y < 2 ^ k →
      dep (t + lenQ k + 1 + lenQ k + 1) (o ^^^ (hb h k ^^^ y)) = Cp k y + if y = 0 then 1 else 0 := by
    intro h y hy
    cases h
    · simp only [hb_false, Nat.zero_xor]
      rw [dep_succ, pB]
      have h1 : o ^^^ 2 ^ k ≠ o ^^^ y := by
        intro e; have := xor_right_inj' e; omega
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' h1)]
      have h2 : (o ^^^ y) ^^^ (o ^^^ 2 ^ k) = 2 ^ k ^^^ y := by
        rw [xor4, Nat.xor_self, Nat.zero_xor, Nat.xor_comm]
      rw [frozenB rB (by rw [h2, ← two_pow_add_eq_xor hy]; omega), dep_succ, pA, dA y hy]
      have hind : (if o = o ^^^ y then 1 else 0) = (if y = 0 then 1 else 0) := by
        by_cases hy0 : y = 0
        · subst hy0; simp
        · have : o ≠ o ^^^ y := by
            intro e; have := xor_right_inj' (e.symm.trans (Nat.xor_zero o).symm); omega
          rw [ite_eq_right_iff.mpr (fun h' => absurd h' this),
            ite_eq_right_iff.mpr (fun h' => absurd h' hy0)]
      rw [hind, Nat.add_zero]
    · simp only [hb_true]
      rw [dep_succ, pB, ← Nat.xor_assoc, dB y hy]
      have hind : (if o ^^^ 2 ^ k = o ^^^ 2 ^ k ^^^ y then 1 else 0) = (if y = 0 then 1 else 0) := by
        by_cases hy0 : y = 0
        · subst hy0; simp
        · have : o ^^^ 2 ^ k ≠ o ^^^ 2 ^ k ^^^ y := by
            intro e; have := xor_right_inj' (e.symm.trans (Nat.xor_zero _).symm); omega
          rw [ite_eq_right_iff.mpr (fun h' => absurd h' this),
            ite_eq_right_iff.mpr (fun h' => absurd h' hy0)]
      rw [hind]
  obtain ⟨pC, dC, rC, SC⟩ := hC o (t + lenQ k + 1 + lenQ k + 1) pB1 dT
  have hlen : lenQ (k + 1) = lenQ k + 1 + lenQ k + 1 + lenC k := rfl
  have ht : t + lenQ (k + 1) = t + lenQ k + 1 + lenQ k + 1 + lenC k := by rw [hlen]; ring
  refine ⟨by rw [ht]; exact pC, fun w hw => by rw [ht]; exact dC w hw, ?_, ?_⟩
  · intro n hn
    by_cases c : n < lenQ k + 1 + lenQ k + 1
    · exact rAB n c
    · have := rC (n - (lenQ k + 1 + lenQ k + 1)) (by rw [hlen] at hn; omega)
      rwa [show t + lenQ k + 1 + lenQ k + 1 + (n - (lenQ k + 1 + lenQ k + 1)) = t + n by omega]
        at this
  · intro n hn hpn w hw
    by_cases c1 : n ≤ lenQ k
    · by_cases hwk : w < 2 ^ k
      · exact SA n c1 hpn w hwk
      · rw [frozenB (fun i hi => rA i (by omega)) (by rw [xor_xor_cancel_right']; omega),
          hd w hw]
        exact Nat.zero_le _
    by_cases c2 : n < lenQ k + 1 + lenQ k + 1
    · exfalso
      have : pos (t + n) ^^^ (o ^^^ 2 ^ k) < 2 ^ k := by
        by_cases c3 : n - (lenQ k + 1) < lenQ k
        · have := rB (n - (lenQ k + 1)) c3
          rwa [show t + lenQ k + 1 + (n - (lenQ k + 1)) = t + n by omega] at this
        · rw [show t + n = t + lenQ k + 1 + lenQ k by omega, pB, Nat.xor_self]; exact hK
      rw [hpn, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
      omega
    · have := SC (n - (lenQ k + 1 + lenQ k + 1)) (by rw [hlen] at hn; omega)
        (by rwa [show t + lenQ k + 1 + lenQ k + 1 + (n - (lenQ k + 1 + lenQ k + 1)) = t + n
          by omega]) w hw
      rwa [show t + lenQ k + 1 + lenQ k + 1 + (n - (lenQ k + 1 + lenQ k + 1)) = t + n by omega]
        at this

end OeisA340488
