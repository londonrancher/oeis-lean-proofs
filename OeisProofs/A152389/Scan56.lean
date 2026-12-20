import OeisProofs.Rows.G56

/-!
# A152389, a(56): the kernel scan

For each generation `T < 246`, the row of 56 cells has a live cell outside
`c0 ∪ c1 ∪ BG T`, where `c0`, `c1` are the two phases of the stationary core found at
generation 246 (`g56_0`) and `BG T` is the four gliders `g56_1 … g56_4` traced back from
generation 246 to generation `T` along their tracks (phase `(T - 246) mod 4`, shifted by
`⌊(T - 246) / 4⌋` velocity steps).
-/

namespace Life.Rows.A56

open Life Rows.FastG

/-- The glider `g` traced to time `T` (relative to generation 246). -/
def trace (g : PG) (T : ℕ) : List C :=
  let d : ℤ := (T : ℤ) - 246
  let m : ℤ := d / 4
  let r : ℕ := (d % 4).toNat
  (g.ph.getD r []).map fun c => (c.1 + m * g.v.1, c.2 + m * g.v.2)

/-- Allowed cells at generation `T`. -/
def allow (T : ℕ) : List C :=
  g56_0.ph.getD 0 [] ++ g56_0.ph.getD 1 [] ++ trace g56_1 T ++ trace g56_2 T ++
    trace g56_3 T ++ trace g56_4 T

/-- Scan `k` generations from `T`, requiring a live cell outside `allow` at each. -/
def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, T, M => (M &&& enc (allow T) != M) && match fstep M with
    | none => false
    | some M' => scan k (T + 1) M'

theorem scan_ok : scan 246 0 (enc (rowL 56)) = true := by decide +kernel

theorem idx_dec (j : ℕ) : idx (dec j) = j := by
  unfold idx dec; simp; omega

theorem escape_of_bits {s : Finset C} {M : ℕ} (h : Rep s M) (L : List C)
    (hb : (M &&& enc L != M) = true) : ∃ c ∈ s, c ∉ L := by
  have hne : M &&& enc L ≠ M := by simpa using hb
  obtain ⟨j, hj⟩ : ∃ j, (M &&& enc L).testBit j ≠ M.testBit j := by
    by_contra hall; push Not at hall; exact hne (Nat.eq_of_testBit_eq hall)
  rw [Nat.testBit_and] at hj
  have hM : M.testBit j = true := by
    cases hm : M.testBit j <;> simp_all
  have hE : (enc L).testBit j = false := by
    cases he : (enc L).testBit j <;> simp_all
  refine ⟨dec j, (testBit_of_rep h j).mp hM, fun hc => ?_⟩
  have := (testBit_enc L j).mpr ⟨dec j, hc, idx_dec j⟩
  rw [hE] at this; exact absurd this (by simp)

theorem scan_spec : ∀ k T {s : Finset C} {M : ℕ}, Rep s M → scan k T M = true →
    ∀ i, i < k → ∃ c ∈ run s i, c ∉ allow (T + i) := by
  intro k
  induction k with
  | zero => intro T s M _ _ i hi; omega
  | succ k ih =>
    intro T s M h hs i hi
    simp only [scan, Bool.and_eq_true] at hs
    obtain ⟨hb, hs⟩ := hs
    rcases hf : fstep M with _ | M'
    · rw [hf] at hs; exact absurd hs (by simp)
    rw [hf] at hs
    rcases i with _ | i
    · simpa [run_zero] using escape_of_bits h _ hb
    · have e : run s (i + 1) = run (run s 1) i := by rw [show i + 1 = 1 + i by ring, run_add]
      rw [e, show T + (i + 1) = (T + 1) + i by ring]
      exact ih (T + 1) (by simpa [run_succ, run_zero] using fstep_rep h hf) hs i (by omega)

/-- **Kernel scan.** Before generation 246 the row of 56 cells always has a live cell outside
the core phases and the backward glider tracks. -/
theorem escape_before_246 : ∀ T, T < 246 → ∃ c ∈ run (row 56) T, c ∉ allow T := by
  intro T hT
  have hrep : Rep (row 56) (enc (rowL 56)) := by
    have := rep_enc (L := rowL 56) dec56.2.1 dec56.2.2
    simpa [row] using this
  simpa using scan_spec 246 0 hrep scan_ok T hT

end Life.Rows.A56

#print axioms Life.Rows.A56.escape_before_246
