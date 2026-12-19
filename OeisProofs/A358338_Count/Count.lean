import OeisProofs.A358338_Growth.Growth

/-!
# A358338: how often a value occurs among the first `k` terms

OEIS A358338 lists the empirical observation that the number of occurrences of `x` among the
first `k` terms is approximately `√(2 k) - x - 1`.  Writing `cnt k x` for that number, we prove,
for all `k ≥ 1`:

* `count_lower` : for every `x ≥ 1`, `√(2k) ≤ cnt k x + x + log₂ k + 4`;
* `count_upper` : for every `x` not above the running maximum `max_{i ≤ k} a i`,
  `cnt k x + x ≤ √(2k) + log₂ k + 5`;
* `count_lower'`, `count_upper'` : the same with `log₂ √(2k)` (about `½ log₂ k`) in place of
  `log₂ k`, at the price of one more unit in the constant;
* `count_zero_lower`, `count_zero_upper` : the value `0` is the exception, it occurs about
  `√(2k) / 2` times: `√(2k) ≤ 2 cnt k 0 + 1` and `2 cnt k 0 ≤ √(2k) + log₂ k + 6`.

Here `√` is `Nat.sqrt` and `log₂` is `Nat.log 2`.

Proof: with `d = dep k 1` and `D = ⌊(d + 1) / 2⌋`, the walk is past the even record of stage `D`
(time `T < k`) and before the one of stage `D + 1`.  At `T` every site `x ∈ [1, 2D - 3]` has
made `cap D x - df x` departures with `df x ≤ log₂ D + 1` (`df_le_log`), and `cap D x + x ≥ 2D - 2`;
before the next record every site has made at most `cap (D + 1) x` departures, and
`cap (D + 1) x + x ≤ 2 D + 1`.  The time `k` is squeezed between `T` (bounded below by
`time_lower`) and `Σ cap (D + 1)` (`record_bound`), which gives
`√(2 k) ≤ 2 D + 1` and `2 D ≤ √(2 k) + log₂ D + 4`.
-/

namespace OeisA358338

open Finset

/-- The number of `i ∈ [1, k]` with `a i = x`. -/
def cnt (k x : ℕ) : ℕ := ((List.range' 1 k).map a).count x

theorem cnt_eq_dep (k x : ℕ) : cnt k x = dep k x := by
  unfold cnt dep
  rw [earlier_eq, List.count_reverse]
  congr 1
  rw [List.range_eq_range', List.range'_eq_map_range, List.range'_eq_map_range,
    List.map_map, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  show a (1 + i) = pos (0 + i)
  rw [show 1 + i = i + 1 by omega, a_eq_pos, Nat.zero_add]

/-- The small numbers: `(log₂ D + 2)² ≤ 4 D` for `D ≥ 3`. -/
theorem log_sq_le (D : ℕ) (hD : 3 ≤ D) : (Nat.log 2 D + 2) * (Nat.log 2 D + 2) ≤ 4 * D := by
  have hp : 2 ^ Nat.log 2 D ≤ D := Nat.pow_log_le_self 2 (by omega)
  have aux : ∀ L, 2 ≤ L → (L + 2) * (L + 2) ≤ 4 * 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ L hL ih =>
      have h1 : L + 2 ≤ 2 ^ L := by
        clear ih
        induction L, hL using Nat.le_induction with
        | base => norm_num
        | succ L _ ih => rw [pow_succ]; omega
      rw [pow_succ]
      have e : (L + 1 + 2) * (L + 1 + 2) = (L + 2) * (L + 2) + 2 * L + 5 := by ring
      omega
  set L := Nat.log 2 D
  rcases Nat.lt_or_ge L 2 with h | h
  · interval_cases L <;> omega
  · have := aux L h
    omega

/-- Locating `k` between two consecutive even records. -/
theorem stage (k : ℕ) (hd : 5 ≤ dep k 1) :
    ∃ D T, 3 ≤ D ∧ 2 * D - 1 ≤ dep k 1 ∧ dep k 1 ≤ 2 * D ∧ T < k ∧ AtRec D T ∧
      NoRec (D + 1) k := by
  set D := (dep k 1 + 1) / 2 with hDdef
  obtain ⟨s, hs, hp, hds⟩ := dep_step_exists k 1 (2 * D - 2) (by omega)
  refine ⟨D, s, by omega, by omega, by omega, hs, ⟨by omega, hp, by omega, ?_⟩, ?_⟩
  · intro s' hs' ⟨h1, h2⟩
    have := dep_lt hs'
    rw [h1] at this
    omega
  · intro s' hs' ⟨h1, h2⟩
    have := dep_lt hs'
    rw [h1] at this
    omega

/-- Before the record of stage `D + 1`, `√(2 k) ≤ 2 D + 1`. -/
theorem sqrt_le_of_noRec (D k : ℕ) (hD : 2 ≤ D) (h : NoRec (D + 1) k) :
    Nat.sqrt (2 * k) ≤ 2 * D + 1 := by
  have h1 := record_bound (by omega : 3 ≤ D + 1) (layersT (D + 1)) h
  have h2 := sum_cap_upper (D + 1) (by omega)
  rw [show 2 * (D + 1) - 2 = 2 * D by omega] at h1 h2
  have : Nat.sqrt (2 * k) < 2 * D + 2 := by
    rw [Nat.sqrt_lt]
    have e : (2 * D + 2) * (2 * D + 2) = 2 * D * (2 * D + 3) + 2 * D + 4 := by ring
    omega
  omega

/-- After the record of stage `D` (time `T < k`), `2 D ≤ √(2 k) + log₂ D + 4`. -/
theorem two_D_le (D T k : ℕ) (h : AtRec D T) (hT : T < k) :
    2 * D ≤ Nat.sqrt (2 * k) + Nat.log 2 D + 4 := by
  have hD := h.1
  have h1 := time_lower h
  have h2 := sum_cap_lower D hD
  have h3 := log_sq_le D hD
  set s := Nat.sqrt (2 * k)
  have hsq : 2 * k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  set c := Nat.log 2 D + 1 with hc
  set N := 2 * D - 2 with hN
  have hkey : N * N + 4 ≤ 2 * k + 2 * (N * c) := by omega
  by_contra hcon
  obtain ⟨w, hw⟩ : ∃ w, N = w + c + 1 := ⟨N - c - 1, by omega⟩
  have hsw : s + 1 ≤ w := by omega
  have h4 : (s + 1) * (s + 1) ≤ w * w := Nat.mul_le_mul hsw hsw
  have e1 : N * N = w * w + 2 * (w * c) + 2 * w + c * c + 2 * c + 1 := by rw [hw]; ring
  have e2 : N * c = w * c + c * c + c := by rw [hw]; ring
  have e3 : (Nat.log 2 D + 2) * (Nat.log 2 D + 2) = c * c + 2 * c + 1 := by rw [hc]; ring
  omega

theorem log_le_log_sqrt (D k : ℕ) (hD : 3 ≤ D) (hk : 5 ≤ k)
    (h2 : 2 * D ≤ Nat.sqrt (2 * k) + Nat.log 2 D + 4) :
    Nat.log 2 D ≤ Nat.log 2 (Nat.sqrt (2 * k)) + 1 := by
  have hl : Nat.log 2 D < D := Nat.log_lt_self 2 (by omega)
  have hs : 3 ≤ Nat.sqrt (2 * k) := by rw [Nat.le_sqrt]; omega
  have hDs : D ≤ Nat.sqrt (2 * k) * 2 := by omega
  have := Nat.log_mono_right (b := 2) hDs
  rw [Nat.log_mul_base (by norm_num) (by omega)] at this
  exact this

/-- The packaged sandwich. -/
theorem core (k : ℕ) (hd : 5 ≤ dep k 1) :
    ∃ D T, 3 ≤ D ∧ T < k ∧ AtRec D T ∧ NoRec (D + 1) k ∧
      Nat.sqrt (2 * k) ≤ 2 * D + 1 ∧ 2 * D ≤ Nat.sqrt (2 * k) + Nat.log 2 D + 4 ∧
      Nat.log 2 D ≤ Nat.log 2 k ∧ Nat.log 2 D ≤ Nat.log 2 (Nat.sqrt (2 * k)) + 1 := by
  obtain ⟨D, T, hD, hd1, hd2, hT, hat, hnr⟩ := stage k hd
  have hk : dep k 1 ≤ k := dep_le k 1
  have h2 := two_D_le D T k hat hT
  exact ⟨D, T, hD, hT, hat, hnr, sqrt_le_of_noRec D k (by omega) hnr, h2,
    Nat.log_mono_right (by omega), log_le_log_sqrt D k hD (by omega) h2⟩

/-- If site `1` has made at most `4` departures, then `k ≤ 12`. -/
theorem small_k (k : ℕ) (hd : dep k 1 ≤ 4) : k ≤ 12 := by
  have hnr : NoRec 3 k := by
    intro s hs ⟨h1, h2⟩
    have := dep_lt hs
    rw [h1] at this
    omega
  have h1 := record_bound (by norm_num : 3 ≤ 3) (layersT 3) hnr
  have e : ∑ x ∈ range (2 * 3 - 2), cap 3 x = 12 := by decide
  omega

theorem small_table : ∀ k, k ≤ 12 → ∀ x, x ≤ 3 → dep k x + x ≤ 6 := by decide +kernel

theorem small_zero : ∀ k, k ≤ 12 → 1 ≤ k → 2 * k < (2 * dep k 0 + 2) * (2 * dep k 0 + 2) := by
  decide +kernel

theorem small_pos : ∀ s, s < 12 → pos s ≤ 3 := by decide +kernel

theorem small_zero_up : ∀ k, k ≤ 12 → dep k 0 ≤ 3 := by decide +kernel

/-! ## Stage-level estimates -/

theorem lower_D {D T k : ℕ} (hD : 3 ≤ D) (hT : T < k) (hat : AtRec D T)
    (hs : Nat.sqrt (2 * k) ≤ 2 * D + 1) (x : ℕ) (hx : 1 ≤ x) :
    Nat.sqrt (2 * k) ≤ dep k x + x + Nat.log 2 D + 4 := by
  rcases Nat.lt_or_ge x (2 * D - 2) with hx2 | hx2
  · have h1 := df_le_log hat x
    unfold df at h1
    have h2 := dep_mono hT.le x
    have h3 : 2 * D - 2 ≤ cap D x + x := by unfold cap; split_ifs <;> omega
    omega
  · omega

theorem upper_D {D k : ℕ} (hD : 3 ≤ D) (hnr : NoRec (D + 1) k)
    (h2 : 2 * D ≤ Nat.sqrt (2 * k) + Nat.log 2 D + 4)
    (x : ℕ) (hx : ∃ i, 1 ≤ i ∧ i ≤ k ∧ x ≤ a i) :
    dep k x + x ≤ Nat.sqrt (2 * k) + Nat.log 2 D + 5 := by
  obtain ⟨i, hi1, hik, hxi⟩ := hx
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [a_eq_pos] at hxi
  have hp := pos_bound (by omega : 3 ≤ D + 1) (layersT (D + 1)) hnr j (by omega)
  have hc := site_bound (by omega : 3 ≤ D + 1) (layersT (D + 1)) hnr x (by omega)
  have h3 : cap (D + 1) x + x ≤ 2 * D + 1 := by unfold cap; split_ifs <;> omega
  omega

/-! ## Main theorems -/

/-- **Lower bound.** For `k ≥ 1` and `x ≥ 1`, `x` occurs at least `√(2k) - x - log₂ k - 4`
times among `a 1, …, a k`. -/
theorem count_lower (k x : ℕ) (hk : 1 ≤ k) (hx : 1 ≤ x) :
    Nat.sqrt (2 * k) ≤ cnt k x + x + Nat.log 2 k + 4 := by
  rw [cnt_eq_dep]
  rcases Nat.lt_or_ge (dep k 1) 5 with hd | hd
  · have := small_k k (by omega)
    have : Nat.sqrt (2 * k) < 5 := by rw [Nat.sqrt_lt]; omega
    omega
  · obtain ⟨D, T, hD, hT, hat, -, hs, -, hl, -⟩ := core k hd
    have := lower_D hD hT hat hs x hx
    omega

/-- **Upper bound.** For `k ≥ 1` and any `x` not exceeding `max_{i ≤ k} a i`, `x` occurs at
most `√(2k) - x + log₂ k + 5` times among `a 1, …, a k`. -/
theorem count_upper (k x : ℕ) (hk : 1 ≤ k) (hx : ∃ i, 1 ≤ i ∧ i ≤ k ∧ x ≤ a i) :
    cnt k x + x ≤ Nat.sqrt (2 * k) + Nat.log 2 k + 5 := by
  rw [cnt_eq_dep]
  rcases Nat.lt_or_ge (dep k 1) 5 with hd | hd
  · have hk12 := small_k k (by omega)
    obtain ⟨i, hi1, hik, hxi⟩ := hx
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [a_eq_pos] at hxi
    have := small_pos j (by omega)
    have := small_table k hk12 x (by omega)
    have : 1 ≤ Nat.sqrt (2 * k) := by rw [Nat.le_sqrt]; omega
    omega
  · obtain ⟨D, T, hD, -, -, hnr, -, h2, hl, -⟩ := core k hd
    have := upper_D hD hnr h2 x hx
    omega

/-- **Lower bound, `½ log₂ k` form.** -/
theorem count_lower' (k x : ℕ) (hk : 1 ≤ k) (hx : 1 ≤ x) :
    Nat.sqrt (2 * k) ≤ cnt k x + x + Nat.log 2 (Nat.sqrt (2 * k)) + 5 := by
  rw [cnt_eq_dep]
  rcases Nat.lt_or_ge (dep k 1) 5 with hd | hd
  · have := small_k k (by omega)
    have : Nat.sqrt (2 * k) < 5 := by rw [Nat.sqrt_lt]; omega
    omega
  · obtain ⟨D, T, hD, hT, hat, -, hs, -, -, hl⟩ := core k hd
    have := lower_D hD hT hat hs x hx
    omega

/-- **Upper bound, `½ log₂ k` form.** -/
theorem count_upper' (k x : ℕ) (hk : 1 ≤ k) (hx : ∃ i, 1 ≤ i ∧ i ≤ k ∧ x ≤ a i) :
    cnt k x + x ≤ Nat.sqrt (2 * k) + Nat.log 2 (Nat.sqrt (2 * k)) + 6 := by
  rw [cnt_eq_dep]
  rcases Nat.lt_or_ge (dep k 1) 5 with hd | hd
  · have hk12 := small_k k (by omega)
    obtain ⟨i, hi1, hik, hxi⟩ := hx
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [a_eq_pos] at hxi
    have := small_pos j (by omega)
    have := small_table k hk12 x (by omega)
    have : 1 ≤ Nat.sqrt (2 * k) := by rw [Nat.le_sqrt]; omega
    omega
  · obtain ⟨D, T, hD, -, -, hnr, -, h2, -, hl⟩ := core k hd
    have := upper_D hD hnr h2 x hx
    omega

/-- **The value `0`, lower bound.** `0` occurs at least `(√(2k) - 1) / 2` times. -/
theorem count_zero_lower (k : ℕ) (hk : 1 ≤ k) : Nat.sqrt (2 * k) ≤ 2 * cnt k 0 + 1 := by
  rw [cnt_eq_dep]
  rcases Nat.lt_or_ge (dep k 1) 5 with hd | hd
  · have hk12 := small_k k (by omega)
    have := small_zero k hk12 hk
    have : Nat.sqrt (2 * k) < 2 * dep k 0 + 2 := by rw [Nat.sqrt_lt]; exact this
    omega
  · obtain ⟨D, T, hD, hT, hat, -, hs, -, -, -⟩ := core k hd
    have h1 := df_zero hat
    unfold df cap at h1
    simp only [↓reduceIte] at h1
    have h2 := dep_mono hT.le 0
    omega

/-- **The value `0`, upper bound.** -/
theorem count_zero_upper (k : ℕ) :
    2 * cnt k 0 ≤ Nat.sqrt (2 * k) + Nat.log 2 k + 6 := by
  rw [cnt_eq_dep]
  rcases Nat.lt_or_ge (dep k 1) 5 with hd | hd
  · have hk12 := small_k k (by omega)
    have := small_zero_up k hk12
    omega
  · obtain ⟨D, T, hD, -, -, hnr, -, h2, hl, -⟩ := core k hd
    have hc := site_bound (by omega : 3 ≤ D + 1) (layersT (D + 1)) hnr 0 (by omega)
    unfold cap at hc
    simp only [↓reduceIte] at hc
    omega

end OeisA358338
