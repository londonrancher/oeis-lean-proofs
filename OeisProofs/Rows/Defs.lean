import OeisProofs.Life.Osc

/-!
# Rows of `n` cells, and the period of the stationary component

`row n` is the one-cell-thick row of `n` cells `(0,0), (1,0), …, (n-1,0)`.

`StatPer s p`: from some generation `T` on, the evolution of `s` is the union of the evolution of
a configuration `S` whose least period is `p` and of finitely many nonempty gliders/spaceships
(each translates by a nonzero vector every 4 generations), all evolving without interaction.
`statPer_unique`: the period `p` is determined by `s`.
-/

namespace Life

def rowL (n : ℕ) : List C := (List.range n).map fun x => ((x : ℤ), 0)

/-- The row of `n` cells. -/
def row (n : ℕ) : Finset C := (rowL n).toFinset

/-- `S` is periodic with least period `p`. -/
def IsLeastPeriod (S : Finset C) (p : ℕ) : Prop :=
  0 < p ∧ run S p = S ∧ ∀ q, 0 < q → q < p → run S q ≠ S

/-- Eventually: a stationary component of least period `p` plus non-interacting moving pieces. -/
def StatPer (s : Finset C) (p : ℕ) : Prop :=
  ∃ (T : ℕ) (S : Finset C) (G : List (Finset C × C)),
    (∀ t, run s (T + t) = run S t ∪ U (G.map fun g => run g.1 t)) ∧
    (∀ g ∈ G, g.2 ≠ 0 ∧ run g.1 4 = shift g.2 g.1 ∧ g.1.Nonempty) ∧ IsLeastPeriod S p

theorem IsLeastPeriod.stab {S : Finset C} {p : ℕ} (h : IsLeastPeriod S p) : Stab S 0 p :=
  stab_of_eq h.1 (by rw [Nat.zero_add, run_zero]; exact h.2.1)

theorem IsLeastPeriod.least {S : Finset C} {p : ℕ} (h : IsLeastPeriod S p) :
    ∀ T q, Stab S T q → p ≤ q :=
  stab_least_period (T := 0) (by rw [Nat.zero_add, run_zero]; exact h.2.1)
    (fun q h1 h2 => by rw [Nat.zero_add, run_zero]; exact h.2.2 q h1 h2)

/-- Every eventually periodic configuration with `G = []` has `StatPer` with its exact period. -/
theorem statPer_of_stab {s : Finset C} {T p : ℕ} (hp : 0 < p) (h : run s (T + p) = run s T)
    (hq : ∀ q, 0 < q → q < p → run s (T + q) ≠ run s T) : StatPer s p := by
  refine ⟨T, run s T, [], fun t => ?_, by simp, hp, ?_, fun q h1 h2 => ?_⟩
  · simp [U, run_add]
  · rw [← run_add]; exact h
  · rw [← run_add]; exact hq q h1 h2

/-- Cells of a moving piece leave every bounded region. -/
theorem glider_escape {g : Finset C} {v : C} (hv : v ≠ 0) (h4 : run g 4 = shift v g) (B : ℤ) :
    ∃ N, ∀ t, N ≤ t → ∀ c ∈ run g t, ¬ (|c.1| ≤ B ∧ |c.2| ≤ B) := by
  obtain ⟨Bg, hBg⟩ := exists_bound ((Finset.range 4).biUnion fun j => run g j)
  refine ⟨4 * (B + Bg + 1).toNat, fun t ht c hc hcB => ?_⟩
  have e := run_periodP h4 (t / 4) (t % 4)
  rw [Nat.div_add_mod] at e
  rw [e, mem_shift] at hc
  obtain ⟨d1, d2⟩ := hBg _ (Finset.mem_biUnion.mpr ⟨t % 4, Finset.mem_range.mpr (Nat.mod_lt _
    (by norm_num)), hc⟩)
  set k : ℕ := t / 4
  have hk : (B + Bg + 1 : ℤ) ≤ k := by
    have h1 : 4 * (B + Bg + 1).toNat ≤ 4 * k + t % 4 := by rw [Nat.div_add_mod]; exact ht
    have h2 : (B + Bg + 1).toNat ≤ k := by omega
    have := Int.self_le_toNat (B + Bg + 1); omega
  simp only [mulv, Prod.fst_sub, Prod.snd_sub] at d1 d2
  have hv' : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h; push Not at h; exact hv (Prod.ext h.1 h.2)
  have hk0 : (0 : ℤ) ≤ k := by positivity
  rcases hv' with h | h
  · have h1 : 1 ≤ |v.1| := Int.one_le_abs h
    have : (k : ℤ) ≤ |k * v.1| := by rw [abs_mul, abs_of_nonneg hk0]; nlinarith
    have := abs_sub_abs_le_abs_sub (k * v.1) (k * v.1 - c.1)
    rw [show (k : ℤ) * v.1 - (k * v.1 - c.1) = c.1 by ring, abs_sub_comm] at this
    linarith [hcB.1]
  · have h1 : 1 ≤ |v.2| := Int.one_le_abs h
    have : (k : ℤ) ≤ |k * v.2| := by rw [abs_mul, abs_of_nonneg hk0]; nlinarith
    have := abs_sub_abs_le_abs_sub (k * v.2) (k * v.2 - c.2)
    rw [show (k : ℤ) * v.2 - (k * v.2 - c.2) = c.2 by ring, abs_sub_comm] at this
    linarith [hcB.2]

theorem gliders_escape (G : List (Finset C × C))
    (hG : ∀ g ∈ G, g.2 ≠ 0 ∧ run g.1 4 = shift g.2 g.1 ∧ g.1.Nonempty) (B : ℤ) :
    ∃ N, ∀ t, N ≤ t → ∀ c ∈ U (G.map fun g => run g.1 t), ¬ (|c.1| ≤ B ∧ |c.2| ≤ B) := by
  induction G with
  | nil => exact ⟨0, fun t _ c hc => by simp [U] at hc⟩
  | cons g G ih =>
    obtain ⟨N1, h1⟩ := ih (fun g' hg' => hG g' (by simp [hg']))
    obtain ⟨N2, h2⟩ := glider_escape (hG g (by simp)).1 (hG g (by simp)).2.1 B
    refine ⟨max N1 N2, fun t ht c hc => ?_⟩
    simp only [List.map_cons, U, List.foldr_cons, Finset.mem_union] at hc
    rcases hc with hc | hc
    · exact h2 t (le_of_max_le_right ht) c hc
    · exact h1 t (le_of_max_le_left ht) c hc

/-- The bounded part of a decomposed evolution is the stationary component. -/
theorem statPer_local {s S : Finset C} {T p : ℕ} {G : List (Finset C × C)}
    (he : ∀ t, run s (T + t) = run S t ∪ U (G.map fun g => run g.1 t))
    (hG : ∀ g ∈ G, g.2 ≠ 0 ∧ run g.1 4 = shift g.2 g.1 ∧ g.1.Nonempty) (hS : IsLeastPeriod S p)
    (B : ℤ) (hB : ∀ t, ∀ c ∈ run S t, |c.1| ≤ B ∧ |c.2| ≤ B) :
    ∃ N, ∀ t, N ≤ t → run S t = (run s (T + t)).filter fun c => |c.1| ≤ B ∧ |c.2| ≤ B := by
  obtain ⟨N, hN⟩ := gliders_escape G hG B
  refine ⟨N, fun t ht => ?_⟩
  ext c
  rw [Finset.mem_filter, he, Finset.mem_union]
  constructor
  · intro hc; exact ⟨Or.inl hc, hB t c hc⟩
  · rintro ⟨hc | hc, hcb⟩
    · exact hc
    · exact absurd hcb (hN t ht c hc)

theorem orbit_bound {S : Finset C} {p : ℕ} (hS : IsLeastPeriod S p) :
    ∃ B : ℤ, ∀ t, ∀ c ∈ run S t, |c.1| ≤ B ∧ |c.2| ≤ B := by
  obtain ⟨B, hB⟩ := hS.stab.bounded
  exact ⟨B, fun t c hc => hB t (Nat.zero_le t) c hc⟩

/-- The period of the stationary component is well defined. -/
theorem statPer_unique {s : Finset C} {p p' : ℕ} (h : StatPer s p) (h' : StatPer s p') : p = p' := by
  obtain ⟨T, S, G, he, hG, hS⟩ := h
  obtain ⟨T', S', G', he', hG', hS'⟩ := h'
  obtain ⟨B1, hB1⟩ := orbit_bound hS
  obtain ⟨B2, hB2⟩ := orbit_bound hS'
  set B := max B1 B2
  have hb1 : ∀ t, ∀ c ∈ run S t, |c.1| ≤ B ∧ |c.2| ≤ B := fun t c hc =>
    ⟨le_max_of_le_left (hB1 t c hc).1, le_max_of_le_left (hB1 t c hc).2⟩
  have hb2 : ∀ t, ∀ c ∈ run S' t, |c.1| ≤ B ∧ |c.2| ≤ B := fun t c hc =>
    ⟨le_max_of_le_right (hB2 t c hc).1, le_max_of_le_right (hB2 t c hc).2⟩
  obtain ⟨N, hN⟩ := statPer_local he hG hS B hb1
  obtain ⟨N', hN'⟩ := statPer_local he' hG' hS' B hb2
  -- for `m ≥ T + T' + N + N'`, `run S (m - T) = run S' (m - T')`
  have key : ∀ m, T + T' + N + N' ≤ m → run S (m - T) = run S' (m - T') := by
    intro m hm
    rw [hN (m - T) (by omega), hN' (m - T') (by omega), show T + (m - T) = m by omega,
      show T' + (m - T') = m by omega]
  have K := T + T' + N + N'
  have l1 : p ≤ p' := by
    refine hS.least (T' + N + N') p' ⟨hS'.1, fun n hn => ?_⟩
    have a := key (T + n + p') (by omega)
    have b := key (T + n) (by omega)
    rw [show T + n + p' - T = n + p' by omega] at a
    rw [show T + n - T = n by omega] at b
    rw [a, b, show T + n + p' - T' = (T + n - T') + p' by omega]
    exact hS'.stab.2 _ (Nat.zero_le _)
  have l2 : p' ≤ p := by
    refine hS'.least (T + N + N') p ⟨hS.1, fun n hn => ?_⟩
    have a := key (T' + n + p) (by omega)
    have b := key (T' + n) (by omega)
    rw [show T' + n + p - T' = n + p by omega] at a
    rw [show T' + n - T' = n by omega] at b
    rw [← a, ← b, show T' + n + p - T = (T' + n - T) + p by omega]
    exact hS.stab.2 _ (Nat.zero_le _)
  omega

end Life
