import OeisProofs.A340488_Sigrist.Sigrist

/-!
# OEIS A340500: the running maximum of A340488

`runMax n = max (A340488(1), …, A340488(n))` (OEIS A340500).

Rémy Sigrist (Jan 13 2021): "Apparently, a(n) AND A340488(n) = A340488(n)", i.e. every term
of A340488 is a bitwise submask of the running maximum.

We work with times `t` (`pos t = a (t + 1)`) and `Mp t = max (pos 0, …, pos t)`.
The proof goes by induction over the blocks of A340488 (`Q_spec`): block `h + 1` is block `h`
at `0` (times `≤ lenQ h`), its xor-translate by `2 ^ h` (`second_copy`, times
`lenQ h + 1 + n`, `n ≤ lenQ h`), and phase C (all values `< 2 ^ (h+1)`, which have all
appeared already).  Along the way we get the stronger fact that the set of values seen up to
time `t` is exactly `[0, Mp t]`.
-/

namespace OeisA340488

set_option linter.unusedVariables false

/-! ## Running maximum in time coordinates -/

/-- `Mp t = max (pos 0, …, pos t)`. -/
def Mp (t : ℕ) : ℕ := (Finset.range (t + 1)).sup pos

theorem le_Mp {s t : ℕ} (h : s ≤ t) : pos s ≤ Mp t :=
  Finset.le_sup (f := pos) (Finset.mem_range.mpr (by omega))

theorem Mp_le {t c : ℕ} (h : ∀ s, s ≤ t → pos s ≤ c) : Mp t ≤ c :=
  Finset.sup_le (fun s hs => h s (by rw [Finset.mem_range] at hs; omega))

theorem exists_Mp (t : ℕ) : ∃ s, s ≤ t ∧ pos s = Mp t := by
  obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup (Finset.range (t + 1)) ⟨0, by simp⟩ pos
  exact ⟨s, by rw [Finset.mem_range] at hs; omega, e.symm⟩

theorem Mp_zero : Mp 0 = pos 0 := by simp [Mp]

theorem Mp_succ (t : ℕ) : Mp (t + 1) = max (Mp t) (pos (t + 1)) := by
  unfold Mp
  rw [Finset.range_add_one, Finset.sup_insert]
  exact max_comm _ _

/-! ## Bits -/

theorem and_two_pow_xor {h p M : ℕ} (hp : p < 2 ^ h) (hM : M < 2 ^ h) (hpm : p &&& M = p) :
    (2 ^ h ^^^ p) &&& (2 ^ h ^^^ M) = 2 ^ h ^^^ p := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e := congrArg (fun x => Nat.testBit x i) hpm
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow] at e ⊢
  by_cases hi : h = i
  · subst hi
    rw [Nat.testBit_lt_two_pow hp, Nat.testBit_lt_two_pow hM]
    simp
  · simp only [hi, decide_false, Bool.false_xor]
    exact e

/-! ## Facts about blocks -/

theorem pos_block (h n : ℕ) (hn : n ≤ lenQ h) : pos n < 2 ^ h := by
  obtain ⟨p, -, r, -⟩ := start h
  rcases Nat.lt_or_ge n (lenQ h) with c | c
  · have := r n c; simpa using this
  · rw [Nat.zero_add] at p
    rw [show n = lenQ h by omega, p]; positivity

theorem Cp_pos (h w : ℕ) (hw : w < 2 ^ h) : 1 ≤ Cp h w := by
  rcases h with _ | h
  · simp [Cp]
  · have := Cp_ge h w hw; have := Nat.one_le_two_pow (n := h); omega

/-- Every value below `2 ^ h` occurs in block `h`. -/
theorem appears (h v : ℕ) (hv : v < 2 ^ h) : ∃ s, s < lenQ h ∧ pos s = v := by
  have hd := count_block h v hv
  rw [count_eq_dep] at hd
  obtain ⟨s, hs, h1, -⟩ := exists_occ v 0 (lenQ h) (by have := Cp_pos h v hv; omega)
  exact ⟨s, hs, h1⟩

/-! ## The main induction -/

/-- At time `t`: `pos t` is a submask of `Mp t`, and every value `≤ Mp t` has occurred. -/
def Good (t : ℕ) : Prop :=
  pos t &&& Mp t = pos t ∧ ∀ v, v ≤ Mp t → ∃ s, s ≤ t ∧ pos s = v

theorem good_block (h : ℕ) : ∀ t, t ≤ lenQ h → Good t := by
  induction h with
  | zero =>
    intro t ht
    have hz : ∀ s, s ≤ t → pos s = 0 := fun s hs => by
      have := pos_block 0 s (by omega); simpa using this
    have hM : Mp t = 0 := Nat.le_zero.mp (Mp_le (fun s hs => by rw [hz s hs]))
    refine ⟨by rw [hz t le_rfl]; simp, fun v hv => ⟨0, Nat.zero_le _, by rw [pos_zero]; omega⟩⟩
  | succ h ih =>
    intro t ht
    have hK : 0 < 2 ^ h := by positivity
    have sc := second_copy h
    by_cases c1 : t ≤ lenQ h
    · exact ih t c1
    by_cases c2 : t ≤ lenQ h + 1 + lenQ h
    · obtain ⟨n, rfl⟩ : ∃ n, t = lenQ h + 1 + n := ⟨t - (lenQ h + 1), by omega⟩
      have hn : n ≤ lenQ h := by omega
      obtain ⟨g1, g2⟩ := ih n hn
      have hpn := pos_block h n hn
      have hMn : Mp n < 2 ^ h := by
        obtain ⟨s, hs, e⟩ := exists_Mp n; rw [← e]; exact pos_block h s (by omega)
      have hM : Mp (lenQ h + 1 + n) = 2 ^ h ^^^ Mp n := by
        apply le_antisymm
        · apply Mp_le
          intro s hs
          rw [← two_pow_add_eq_xor hMn]
          by_cases cs : s ≤ lenQ h
          · have := pos_block h s cs; omega
          · obtain ⟨m, rfl⟩ : ∃ m, s = lenQ h + 1 + m := ⟨s - (lenQ h + 1), by omega⟩
            rw [(sc m (by omega)).1, ← two_pow_add_eq_xor (pos_block h m (by omega))]
            have := le_Mp (show m ≤ n by omega); omega
        · obtain ⟨s, hs, e⟩ := exists_Mp n
          rw [← e, ← (sc s (by omega)).1]
          exact le_Mp (by omega)
      refine ⟨?_, ?_⟩
      · rw [(sc n hn).1, hM]; exact and_two_pow_xor hpn hMn g1
      · intro v hv
        rw [hM, ← two_pow_add_eq_xor hMn] at hv
        by_cases cv : v < 2 ^ h
        · obtain ⟨s, hs, e⟩ := appears h v cv
          exact ⟨s, by omega, e⟩
        · obtain ⟨s, hs, e⟩ := g2 (v - 2 ^ h) (by omega)
          refine ⟨lenQ h + 1 + s, by omega, ?_⟩
          rw [(sc s (by omega)).1, e, ← two_pow_add_eq_xor (by omega : v - 2 ^ h < 2 ^ h)]
          omega
    · -- phase C: every value below `2 ^ (h + 1)` has already occurred
      have e2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := two_pow_succ' h
      have hlt : ∀ s, s ≤ t → pos s < 2 ^ (h + 1) := fun s hs => pos_block (h + 1) s (by omega)
      obtain ⟨s0, hs0, e0⟩ := appears h (2 ^ h - 1) (by omega)
      have hM : Mp t = 2 ^ (h + 1) - 1 := by
        apply le_antisymm
        · apply Mp_le; intro s hs; have := hlt s hs; omega
        · have := le_Mp (show lenQ h + 1 + s0 ≤ t by omega)
          rw [(sc s0 (by omega)).1, e0, ← two_pow_add_eq_xor (by omega : 2 ^ h - 1 < 2 ^ h)]
            at this
          omega
      refine ⟨?_, ?_⟩
      · rw [hM, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hlt t le_rfl)]
      · intro v hv
        rw [hM] at hv
        by_cases cv : v < 2 ^ h
        · obtain ⟨s, hs, e⟩ := appears h v cv; exact ⟨s, by omega, e⟩
        · obtain ⟨s, hs, e⟩ := appears h (v - 2 ^ h) (by omega)
          refine ⟨lenQ h + 1 + s, by omega, ?_⟩
          rw [(sc s (by omega)).1, e, ← two_pow_add_eq_xor (by omega : v - 2 ^ h < 2 ^ h)]
          omega

theorem good (t : ℕ) : Good t := good_block t t (le_lenQ t)

/-- Submask property in time coordinates. -/
theorem pos_and_Mp (t : ℕ) : pos t &&& Mp t = pos t := (good t).1

/-- The values seen up to time `t` are exactly `0, 1, …, Mp t`. -/
theorem seen_of_le_Mp (t v : ℕ) (hv : v ≤ Mp t) : ∃ s, s ≤ t ∧ pos s = v := (good t).2 v hv

/-- The running maximum rises by at most one per step. -/
theorem Mp_succ_le (t : ℕ) : Mp (t + 1) ≤ Mp t + 1 := by
  by_contra hc
  obtain ⟨s, hs, e⟩ := seen_of_le_Mp (t + 1) (Mp t + 1) (by omega)
  rcases Nat.lt_or_ge s (t + 1) with c | c
  · have := le_Mp (show s ≤ t by omega); omega
  · rw [Mp_succ] at hc
    rw [show s = t + 1 by omega] at e
    omega

/-! ## OEIS indexing -/

/-- OEIS A340500 (offset 1): `runMax n = max (a 1, …, a n)`; `runMax 0 = 0` (empty max). -/
def runMax (n : ℕ) : ℕ := (Finset.Icc 1 n).sup a

theorem runMax_zero : runMax 0 = 0 := by simp [runMax]

theorem runMax_succ' (n : ℕ) : runMax (n + 1) = max (runMax n) (a (n + 1)) := by
  unfold runMax
  have : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [this, Finset.sup_insert]
  exact max_comm _ _

theorem runMax_eq_Mp (t : ℕ) : runMax (t + 1) = Mp t := by
  induction t with
  | zero => rw [runMax_succ', runMax_zero, Mp_zero, a_eq_pos]; simp
  | succ t ih => rw [runMax_succ', ih, Mp_succ, a_eq_pos]

end OeisA340488
