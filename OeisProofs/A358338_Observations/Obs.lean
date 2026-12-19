import OeisProofs.A358338_Envelope.Count
import OeisProofs.A358338_Observations.Odd

/-!
# A358338: records grow by one, and a new record `x > 3` is preceded by `1`

The OEIS entry lists as "empirical observations":
* (O2) when `x > 3` appears for the first time, it is preceded by a `1` and followed by `x - 1`;
* (O3) `x - 1` has already occurred earlier (new highest terms grow by `1`).
Both are proved here, for every value, from the even-record invariant `good_of_noRec`
(with the trivial family of layers) and the odd-record invariant `goodO_of_noRec`.
-/

namespace OeisA358338

open Classical

/-- The trivial family of layers. -/
theorem layersT (D : ℕ) : Layers D (fun _ _ => True) :=
  ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩

/-- Even records: before site `1` makes its `(2 D - 1)`-th departure, every position up to
time `t` is at most `2 D - 3`. -/
theorem posE_bound {D : ℕ} (hD : 3 ≤ D) {t : ℕ} (ht : NoRec D t) :
    ∀ s, s ≤ t → pos s + 3 ≤ 2 * D := by
  intro s hs
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h; rw [pos_zero]; omega
  · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact (arrival_cases (Bad := fun _ _ => True) hD s'
      (good_of_noRec hD (layersT D) t ht s' (by omega))).1

/-- **Uniform invariant.** For `m ≥ 4`: as long as site `1` has not made its `(m + 1)`-th
departure, every position is `< m`. -/
theorem below_of_noRec (m t : ℕ) (hm : 4 ≤ m)
    (h : ∀ s, s < t → ¬ (pos s = 1 ∧ dep s 1 = m)) : ∀ s, s ≤ t → pos s < m := by
  intro s hs
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hD : 3 ≤ r + 1 := by omega
    have ht : NoRec (r + 1) t := by
      intro s' hs' hc
      exact h s' hs' ⟨hc.1, by omega⟩
    have := posE_bound hD ht s hs
    omega
  · have hD : 3 ≤ r + 1 := by omega
    have ht : NoRecO (r + 1) t := by
      intro s' hs' hc
      exact h s' hs' ⟨hc.1, by omega⟩
    have := posO_bound hD ht s hs
    omega

/-- **First exceedance.** For `m ≥ 4`, the first time the walk reaches a value `≥ m`, the value
is exactly `m` and the walk comes from `1`. -/
theorem first_exceed (m t : ℕ) (hm : 4 ≤ m) (hp : m ≤ pos t) (hb : ∀ s, s < t → pos s < m) :
    1 ≤ t ∧ pos (t - 1) = 1 ∧ pos t = m := by
  by_cases hc : ∃ s, s < t ∧ pos s = 1 ∧ dep s 1 = m
  · obtain ⟨s, hs, h1, hd⟩ := hc
    have hps : pos (s + 1) = m := by
      rw [pos_succ, h1, hd]; omega
    have hst : s + 1 = t := by
      by_contra hne
      have := hb (s + 1) (by omega)
      omega
    subst hst
    exact ⟨by omega, by simpa using h1, hps⟩
  · push Not at hc
    have := below_of_noRec m t hm (fun s hs h => hc s hs h.1 h.2) t le_rfl
    omega

theorem pos_8 : pos 8 = 3 := by decide +kernel
theorem pos_3 : pos 3 = 2 := by decide +kernel
theorem pos_1 : pos 1 = 1 := by decide +kernel
theorem pos_lt_4 : ∀ s, s < 9 → pos s < 4 := by decide +kernel
theorem pos_lt_3 : ∀ s, s < 4 → pos s < 3 := by decide +kernel
theorem pos_lt_2 : ∀ s, s < 2 → pos s < 2 := by decide +kernel

/-- **(O3) Records grow by one.** If the walk is at `m ≥ 1` at time `t`, then it was at
`m - 1` at some earlier time. -/
theorem prev_exists (t m : ℕ) (h : pos t = m) (hm : 1 ≤ m) : ∃ s, s < t ∧ pos s = m - 1 := by
  by_cases h5 : 5 ≤ m
  · have hex : ∃ u, m - 1 ≤ pos u := ⟨t, by omega⟩
    let t0 := Nat.find hex
    have h0 : m - 1 ≤ pos t0 := Nat.find_spec hex
    have hb : ∀ s, s < t0 → pos s < m - 1 := fun s hs => by
      have := Nat.find_min hex hs
      omega
    obtain ⟨-, -, hpt0⟩ := first_exceed (m - 1) t0 (by omega) h0 hb
    refine ⟨t0, ?_, hpt0⟩
    by_contra hle
    have : t0 ≤ t := Nat.find_min' hex (by omega)
    have : t0 = t := by omega
    rw [this] at hpt0
    omega
  · interval_cases m
    · refine ⟨0, ?_, pos_zero⟩
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; rw [pos_zero] at h; omega
      · exact h0
    · refine ⟨1, ?_, pos_1⟩
      by_contra hc
      have := pos_lt_2 t (by omega); omega
    · refine ⟨3, ?_, pos_3⟩
      by_contra hc
      have := pos_lt_3 t (by omega); omega
    · refine ⟨8, ?_, pos_8⟩
      by_contra hc
      have := pos_lt_4 t (by omega); omega

/-- Every value below a visited value was visited no later. -/
theorem exists_le_of_ge (d : ℕ) : ∀ s x, pos s = x + d → ∃ s', s' ≤ s ∧ pos s' = x := by
  induction d with
  | zero => intro s x h; exact ⟨s, le_rfl, by simpa using h⟩
  | succ d ih =>
    intro s x h
    obtain ⟨s1, hs1, hp1⟩ := prev_exists s (x + (d + 1)) h (by omega)
    obtain ⟨s', hs', hp'⟩ := ih s1 x (by rw [hp1]; omega)
    exact ⟨s', by omega, hp'⟩

/-- Every natural number is visited. -/
theorem pos_surj (m : ℕ) : ∃ t, pos t = m := by
  have hD : 3 ≤ m + 3 := by omega
  obtain ⟨s, -, hs⟩ := record_exists hD (layersT (m + 3))
    (∑ x ∈ Finset.range (2 * (m + 3) - 2), cap (m + 3) x + 1) (by simp)
  obtain ⟨s', -, hs'⟩ := exists_le_of_ge (m + 4) (s + 1) m (by rw [hs]; omega)
  exact ⟨s', hs'⟩

/-- **(O2) A new value `x > 3` is preceded by `1`.** -/
theorem first_preceded_by_one (t x : ℕ) (hx : 3 < x) (h : pos (t + 1) = x)
    (hf : ∀ s, s ≤ t → pos s ≠ x) : pos t = 1 := by
  have hb : ∀ s, s < t + 1 → pos s < x := by
    intro s hs
    by_contra hc
    obtain ⟨s', hs', hp'⟩ := exists_le_of_ge (pos s - x) s x (by omega)
    exact hf s' (by omega) hp'
  obtain ⟨-, h1, -⟩ := first_exceed x (t + 1) (by omega) (by omega) hb
  simpa using h1

/-- **(O2') A new value `x ≥ 1` is followed by `x - 1`** (first visit to `x` moves by `1`). -/
theorem first_followed (t x : ℕ) (hx : 1 ≤ x) (h : pos t = x) (hf : ∀ s, s < t → pos s ≠ x) :
    pos (t + 1) = x - 1 := by
  have hd : dep t x = 0 := by
    by_contra hc
    obtain ⟨s, hs, hp, -⟩ := dep_step_exists t x 0 (by omega)
    exact hf s hs hp
  rw [pos_succ, h, hd]
  omega

/-! ## The statements for `a` (OEIS offset `1`) -/

/-- (O3) For `a`: if `a n = m ≥ 1` then `m - 1` occurs earlier. -/
theorem a_prev (n m : ℕ) (h : a n = m) (hm : 1 ≤ m) :
    ∃ i, 1 ≤ i ∧ i < n ∧ a i = m - 1 := by
  obtain ⟨s, hs, hp⟩ := prev_exists (n - 1) m h hm
  exact ⟨s + 1, by omega, by omega, hp⟩

/-- Every term is at most one more than some earlier term (new records grow by `1`). -/
theorem a_le_succ_earlier (n : ℕ) (hn : 2 ≤ n) : ∃ i, 1 ≤ i ∧ i < n ∧ a n ≤ a i + 1 := by
  by_cases h0 : a n = 0
  · exact ⟨1, le_rfl, hn, by rw [h0]; omega⟩
  · obtain ⟨i, h1, h2, h3⟩ := a_prev n (a n) rfl (by omega)
    exact ⟨i, h1, h2, by omega⟩

/-- Every natural number occurs in `a`. -/
theorem a_surj (m : ℕ) : ∃ n, 1 ≤ n ∧ a n = m := by
  obtain ⟨t, ht⟩ := pos_surj m
  exact ⟨t + 1, by omega, ht⟩

/-- (O2) For `a`: when `x > 3` occurs for the first time, at `a (n + 1)`, then `n ≥ 1`,
`a n = 1` and `a (n + 2) = x - 1`. -/
theorem a_first_occurrence (n x : ℕ) (hx : 3 < x) (h : a (n + 1) = x)
    (hf : ∀ i, 1 ≤ i → i ≤ n → a i ≠ x) : 1 ≤ n ∧ a n = 1 ∧ a (n + 2) = x - 1 := by
  have hf' : ∀ s, s < n → pos s ≠ x := fun s hs => hf (s + 1) (by omega) (by omega)
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rw [a_eq_pos, pos_zero] at h; omega
    · exact h0
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  refine ⟨hn, ?_, ?_⟩
  · exact first_preceded_by_one n' x hx h (fun s hs => hf' s (by omega))
  · exact first_followed (n' + 1) x (by omega) h hf'

end OeisA358338
