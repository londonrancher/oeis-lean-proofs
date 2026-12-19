import OeisProofs.A340488.PhaseC

/-!
# OEIS A340488: Hutchinson's and Sloane's conjectures

`a 1 = 0`, `a (n + 1) = a n XOR y n`, `y n = #{m < n : a m = a n}`.

Write `π v n` for the number of `m ∈ [1, n]` with `a m = v`, i.e.
`((List.range' 1 n).map a).count v`.

* `count_block`: for every `h` and `v < 2 ^ h`, `π v (lenQ h) = Cp h v`, where
  `3 · lenQ (h + 1) = 2 + 10 · 4 ^ h` (`lenQ_closed`) and `Cp` is the explicit profile of
  `Cp.lean` (`Cp h 0 = 2 ^ h`, `Cp (k+2) w = 2^(k+1) + Cp (k+1) w` for `w < 2^k`,
  `Cp (k+2) w = 3·2^k` for `2^k ≤ w < 2^(k+1)`, and `Cp k` is symmetric under `w ↦ 2^k-1-w`).
* `count_pow_four`: for `h ≥ 2` and `v < 2 ^ h`, `π v (4 ^ h) = Cp h v + [v = 0]`.
* `hutchinson`: for every `h` and `v < 2 ^ h`, `3 · 2 ^ h ≤ 4 · π v (4 ^ h)`
  (each value below `2 ^ h` appears at least `(3/4) · 2 ^ h` times among the first `4 ^ h`
  terms); `hutchinson_sharp`: equality for `v = 2 ^ (h - 2)`, `h ≥ 2`.
* `sloane_le`: `π i n ≤ π 0 n` for all `i, n`; `sloane_first`: the first time `π 0 n = m`
  (`m ≥ 1`), `π i n < m` for all `i ≠ 0`.
-/

namespace OeisA340488

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Closed form of the profile -/

/-- Closed form of `Cp`: with `u = min w (2^k - 1 - w)`, `Cp k w = 2 ^ k` if `u = 0` and
`2 ^ k - 2 ^ ⌊log₂ u⌋` otherwise. -/
theorem Cp_closed (k w : ℕ) (hw : w < 2 ^ k) :
    Cp k w = if min w (2 ^ k - 1 - w) = 0 then 2 ^ k
      else 2 ^ k - 2 ^ Nat.log 2 (min w (2 ^ k - 1 - w)) := by
  induction k using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    match k with
    | 0 =>
      obtain rfl : w = 0 := by simpa using hw
      simp [Cp]
    | 1 =>
      have : min w (2 ^ 1 - 1 - w) = 0 := by omega
      rw [this]; simp [Cp]
    | k + 2 =>
      have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      -- reduce to the lower half
      have key : ∀ w', w' < 2 ^ (k + 1) →
          Cp (k + 2) w' = if w' = 0 then 2 ^ (k + 2) else 2 ^ (k + 2) - 2 ^ Nat.log 2 w' := by
        intro w' hw'
        by_cases h0 : w' < 2 ^ k
        · rw [Cp_low k w' h0, ih (k + 1) (by omega) w' (by omega)]
          have hm : min w' (2 ^ (k + 1) - 1 - w') = w' := by omega
          rw [hm]
          split_ifs with hz
          · rw [pow_succ]; ring
          · have := Nat.pow_log_le_self 2 hz
            have h3 : 2 ^ Nat.log 2 w' ≤ 2 ^ k := by omega
            omega
        · rw [Cp_mid k w' (by omega) hw']
          have hz : w' ≠ 0 := by have := Nat.one_le_two_pow (n := k); omega
          simp only [hz, ite_false]
          rw [Nat.log_eq_of_pow_le_of_lt_pow (by omega) hw']
          omega
      by_cases hlo : w < 2 ^ (k + 1)
      · have hm : min w (2 ^ (k + 2) - 1 - w) = w := by omega
        rw [hm, key w hlo]
      · have hm : min w (2 ^ (k + 2) - 1 - w) = 2 ^ (k + 2) - 1 - w := by omega
        rw [hm, ← Cp_symm (k + 1) w hw, key _ (by omega)]

/-! ## Lengths -/

theorem len_closed (τ : ℕ) : 3 * lenI τ = 4 ^ (τ + 2) + 5 ∧ 3 * lenR τ + 8 = 2 * 4 ^ (τ + 1) := by
  induction τ with
  | zero => exact ⟨rfl, rfl⟩
  | succ τ ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : (4 : ℕ) ^ (τ + 1 + 2) = 4 * 4 ^ (τ + 2) := by ring
    have e2 : (4 : ℕ) ^ (τ + 1 + 1) = 4 * 4 ^ (τ + 1) := by ring
    have e3 : (4 : ℕ) ^ (τ + 2) = 4 * 4 ^ (τ + 1) := by ring
    have hr : 3 * lenR (τ + 1) + 8 = 2 * 4 ^ (τ + 1 + 1) := by
      rw [lenR_succ]; omega
    refine ⟨?_, hr⟩
    rw [lenI_succ]; omega

theorem lenQ_closed (h : ℕ) : 3 * lenQ (h + 1) = 2 + 10 * 4 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have hq : lenQ (h + 1 + 1) = lenQ (h + 1) + 1 + lenQ (h + 1) + 1 + lenC (h + 1) := rfl
    rcases h with _ | j
    · rfl
    · have hc : lenC (j + 1 + 1) = lenR (j + 1) + 1 + lenI j + lenR (j + 1) := rfl
      obtain ⟨h1, -⟩ := len_closed j
      obtain ⟨-, h2⟩ := len_closed (j + 1)
      have e1 : (4 : ℕ) ^ (j + 1 + 1) = 4 * 4 ^ (j + 1) := by ring
      have e2 : (4 : ℕ) ^ (j + 2) = 4 * 4 ^ (j + 1) := by ring
      have e3 : (4 : ℕ) ^ (j + 1 + 1 + 1) = 4 * 4 ^ (j + 1 + 1) := by ring
      rw [hq, hc]
      omega

theorem le_lenQ (k : ℕ) : k ≤ lenQ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => show k + 1 ≤ lenQ k + 1 + lenQ k + 1 + lenC k; omega

/-! ## The walk from the start -/

theorem start (k : ℕ) :
    pos (0 + lenQ k) = 0 ∧
    (∀ w, w < 2 ^ k → dep (0 + lenQ k) (0 ^^^ w) = Cp k w) ∧
    (∀ n, n < lenQ k → pos (0 + n) ^^^ 0 < 2 ^ k) ∧
    (∀ n, n ≤ lenQ k → pos (0 + n) = 0 → ∀ w, w < 2 ^ k → dep (0 + n) (0 ^^^ w) ≤ dep (0 + n) 0) :=
  Q_spec k 0 0 pos_zero (fun w _ => dep_zero _)

/-- Exact counts at the end of block `h`: among the first `lenQ h` terms, every `v < 2 ^ h`
occurs exactly `Cp h v` times. -/
theorem count_block (h v : ℕ) (hv : v < 2 ^ h) :
    ((List.range' 1 (lenQ h)).map a).count v = Cp h v := by
  rw [count_eq_dep]
  have := (start h).2.1 v hv
  rwa [Nat.zero_xor, Nat.zero_add] at this

/-- Among the first `lenQ h` terms all values are below `2 ^ h`, and `a (lenQ h + 1) = 0`,
`a (lenQ h + 2) = 2 ^ h`. -/
theorem block_values (h : ℕ) :
    (∀ n, 1 ≤ n → n ≤ lenQ h + 1 → a n < 2 ^ h) ∧ a (lenQ h + 1) = 0 ∧ a (lenQ h + 2) = 2 ^ h := by
  obtain ⟨p, d, r, -⟩ := start h
  rw [Nat.zero_add] at p
  have d0 : dep (lenQ h) 0 = 2 ^ h := by
    have := d 0 (by positivity); rwa [Nat.zero_xor, Nat.zero_add, Cp_zero] at this
  refine ⟨?_, ?_, ?_⟩
  · intro n h1 h2
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    rw [a_eq_pos]
    by_cases ht : t < lenQ h
    · have := r t ht; rwa [Nat.zero_add, Nat.xor_zero] at this
    · rw [show t = lenQ h by omega, p]; positivity
  · rw [a_eq_pos, p]
  · rw [show lenQ h + 2 = (lenQ h + 1) + 1 by ring, a_eq_pos, pos_succ, p, d0, Nat.zero_xor]

/-- For `h ≥ 2`, the count of each `v < 2 ^ h` among the first `4 ^ h` terms. -/
theorem count_pow_four (h v : ℕ) (h2 : 2 ≤ h) (hv : v < 2 ^ h) :
    ((List.range' 1 (4 ^ h)).map a).count v = Cp h v + if v = 0 then 1 else 0 := by
  rw [count_eq_dep]
  obtain ⟨p, d, r, -⟩ := start h
  rw [Nat.zero_add] at p
  have hK : 0 < 2 ^ h := by positivity
  have d0 : dep (lenQ h) 0 = 2 ^ h := by
    have := d 0 hK; rwa [Nat.zero_xor, Nat.zero_add, Cp_zero] at this
  have p1 : pos (lenQ h + 1) = 2 ^ h := by rw [pos_succ, p, d0, Nat.zero_xor]
  have r' : ∀ i, i < lenQ h → pos (0 + i) ^^^ 0 < 2 ^ h := r
  have pre : ∀ w, w < 2 ^ h → dep (lenQ h + 1) (2 ^ h ^^^ w) = 0 := by
    intro w hw
    rw [dep_succ, p, ← two_pow_add_eq_xor hw]
    have hne : (0 : ℕ) ≠ 2 ^ h + w := by omega
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' hne), Nat.add_zero]
    have := frozenB (t := 0) (n := lenQ h) (o := 0) (v := 2 ^ h + w) (k := h) r'
      (by rw [Nat.xor_zero]; omega)
    rw [Nat.zero_add] at this
    rw [this, dep_zero]
  obtain ⟨-, -, rB, -⟩ := Q_spec h (2 ^ h) (lenQ h + 1) p1 pre
  -- the time `4 ^ h` lies in the second block
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 2 := ⟨h - 2, by omega⟩
  have hq : 3 * lenQ (g + 2) = 2 + 10 * 4 ^ (g + 1) := lenQ_closed (g + 1)
  have e4 : (4 : ℕ) ^ (g + 2) = 4 * 4 ^ (g + 1) := by ring
  have e5 : 1 ≤ 4 ^ (g + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hn : 4 ^ (g + 2) = lenQ (g + 2) + 1 + (4 ^ (g + 2) - (lenQ (g + 2) + 1)) := by omega
  have hle : 4 ^ (g + 2) - (lenQ (g + 2) + 1) ≤ lenQ (g + 2) := by omega
  rw [hn]
  rw [frozenB (o := 2 ^ (g + 2)) (k := g + 2) (fun i hi => rB i (by omega))
    (by rw [Nat.xor_comm, ← two_pow_add_eq_xor hv]; omega)]
  have dv : dep (lenQ (g + 2)) v = Cp (g + 2) v := by
    have := d v hv; rwa [Nat.zero_add, Nat.zero_xor] at this
  rw [dep_succ, p, dv]
  by_cases h0 : v = 0
  · subst h0; simp
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' (Ne.symm h0)),
      ite_eq_right_iff.mpr (fun h' => absurd h' h0)]

/-! ## Hutchinson's conjecture -/

/-- **Hutchinson's conjecture.** Among the first `4 ^ h` terms, each value `v < 2 ^ h` appears
at least `(3/4) · 2 ^ h` times. -/
theorem hutchinson (h v : ℕ) (hv : v < 2 ^ h) :
    3 * 2 ^ h ≤ 4 * ((List.range' 1 (4 ^ h)).map a).count v := by
  match h with
  | 0 =>
    rw [show (4 : ℕ) ^ 0 = lenQ 0 from rfl, count_block 0 v hv]
    simp [Cp]
  | 1 =>
    rw [show (4 : ℕ) ^ 1 = lenQ 1 from rfl, count_block 1 v hv]
    simp [Cp]
  | g + 2 =>
    rw [count_pow_four (g + 2) v (by omega) hv]
    have := Cp_ge_three g v hv
    have e : (2 : ℕ) ^ (g + 2) = 4 * 2 ^ g := by ring
    omega

/-- The bound of `hutchinson` is attained at `v = 2 ^ (h - 2)` for every `h ≥ 2`. -/
theorem hutchinson_sharp (h : ℕ) (h2 : 2 ≤ h) :
    4 * ((List.range' 1 (4 ^ h)).map a).count (2 ^ (h - 2)) = 3 * 2 ^ h := by
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 2 := ⟨h - 2, by omega⟩
  have hv : 2 ^ g < 2 ^ (g + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [show g + 2 - 2 = g by omega, count_pow_four (g + 2) (2 ^ g) (by omega) hv,
    Cp_mid g (2 ^ g) le_rfl (Nat.pow_lt_pow_right (by norm_num) (by omega))]
  have : (2 : ℕ) ^ g ≠ 0 := by positivity
  simp [this]
  ring

/-- The minimum over `v < 2 ^ h` of the counts among the first `4 ^ h` terms is exactly
`(3/4) · 2 ^ h` for `h ≥ 2`. -/
theorem hutchinson_min (h : ℕ) (h2 : 2 ≤ h) :
    (∀ v, v < 2 ^ h → 3 * 2 ^ h ≤ 4 * ((List.range' 1 (4 ^ h)).map a).count v) ∧
    ∃ v, v < 2 ^ h ∧ 4 * ((List.range' 1 (4 ^ h)).map a).count v = 3 * 2 ^ h :=
  ⟨fun v hv => hutchinson h v hv,
    ⟨2 ^ (h - 2), Nat.pow_lt_pow_right (by norm_num) (by omega), hutchinson_sharp h h2⟩⟩

/-! ## Sloane's conjecture -/

/-- Whenever the walk is at `0`, no value has been left more often than `0`. -/
theorem dep_le_dep_zero (t v : ℕ) (hp : pos t = 0) : dep t v ≤ dep t 0 := by
  obtain ⟨-, -, r, S⟩ := start t
  have ht : t ≤ lenQ t := le_lenQ t
  by_cases hv : v < 2 ^ t
  · have := S t ht (by rw [Nat.zero_add]; exact hp) v hv
    rwa [Nat.zero_add, Nat.zero_xor] at this
  · have := frozenB (t := 0) (n := t) (o := 0) (v := v) (k := t)
      (fun i hi => r i (by omega)) (by rw [Nat.xor_zero]; omega)
    rw [Nat.zero_add] at this
    rw [this, dep_zero]
    exact Nat.zero_le _

theorem exists_zero_after (n : ℕ) : ∃ m, pos (n + m) = 0 := by
  refine ⟨lenQ n - n, ?_⟩
  rw [show n + (lenQ n - n) = lenQ n by have := le_lenQ n; omega]
  have := (start n).1
  rwa [Nat.zero_add] at this

/-- **Sloane's conjecture, first part.** For all `n` and `i`, `π i n ≤ π 0 n`. -/
theorem sloane_le (n i : ℕ) :
    ((List.range' 1 n).map a).count i ≤ ((List.range' 1 n).map a).count 0 := by
  rw [count_eq_dep, count_eq_dep]
  classical
  let m := Nat.find (exists_zero_after n)
  have hm : pos (n + m) = 0 := Nat.find_spec (exists_zero_after n)
  have hmin : ∀ i, i < m → pos (n + i) ≠ 0 := fun i hi => Nat.find_min (exists_zero_after n) hi
  have h1 : dep (n + m) 0 = dep n 0 := dep_frame n m 0 hmin
  have h2 := dep_mono n m i
  have h3 := dep_le_dep_zero (n + m) i hm
  omega

/-- At every occurrence of `0` (at index `n ≥ 1`), every other value has strictly fewer
occurrences than `0` among the first `n` terms. -/
theorem count_lt_at_zero (n i : ℕ) (hn : 1 ≤ n) (ha : a n = 0) (hi : i ≠ 0) :
    ((List.range' 1 n).map a).count i < ((List.range' 1 n).map a).count 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [a_eq_pos] at ha
  rw [count_eq_dep, count_eq_dep, dep_succ, dep_succ, ha,
    ite_eq_right_iff.mpr (fun h' => absurd h' (Ne.symm hi)), ite_eq_left_iff.mpr (fun h' => absurd rfl h')]
  have := dep_le_dep_zero t i ha
  omega

/-- **Sloane's conjecture, second part.** The first time `π 0 n = m` (`m ≥ 1`), every
`i ≠ 0` has `π i n < m`. -/
theorem sloane_first (m n : ℕ) (hm : 1 ≤ m)
    (hn : ((List.range' 1 n).map a).count 0 = m)
    (hfirst : ∀ n', n' < n → ((List.range' 1 n').map a).count 0 ≠ m)
    (i : ℕ) (hi : i ≠ 0) : ((List.range' 1 n).map a).count i < m := by
  rw [count_eq_dep] at hn
  have hn1 : 1 ≤ n := by
    rcases n with _ | n
    · rw [dep_zero] at hn; omega
    · omega
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  have hprev := hfirst t (by omega)
  rw [count_eq_dep] at hprev
  have ha : a (t + 1) = 0 := by
    rw [a_eq_pos]
    by_contra hne
    rw [dep_succ, ite_eq_right_iff.mpr (fun h' => absurd h' hne), Nat.add_zero] at hn
    exact hprev hn
  have := count_lt_at_zero (t + 1) i hn1 ha hi
  simp only [count_eq_dep] at this ⊢
  omega

end OeisA340488
