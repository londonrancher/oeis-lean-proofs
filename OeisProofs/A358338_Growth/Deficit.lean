import OeisProofs.A358338_Growth.Setup
import OeisProofs.A358338_Growth.Comb

/-!
# A358338: the deficits at an even record are logarithmic

At the record time (`AtRec D T`), the *deficit* of a site `x` is `df D T x = cap D x - dep T x`,
the number of departures it could still have made.  A site `y ≥ 2` has an *unfilled* level `l`
when `1 ≤ l ≤ 2 D - 2 - y` and no arrival at `y` had level `l`.  The source of that missing
arrival (`srcx D y l`) has not made the corresponding departure, so its deficit is `≥ l`.

Double counting (`Comb.lean`) then shows that for each level `l` the sites with deficit `≥ l`
are permuted by the level-`l` landing map `x ↦ |2 x - (2 D - 1 - l)|` (up to the parity shift).
Doubling runs between consecutive levels forces a run of `2 ^ (l - 1)` sites with positive
deficit, which must avoid `D - 1` and `D`; hence every deficit is at most `log₂ D + 1`.
-/

namespace OeisA358338

open Classical

/-- Deficit of a site at time `T`. -/
def df (D T x : ℕ) : ℕ := cap D x - dep T x

/-- Levels (as natural numbers) of the arrivals at `y` before `T`. -/
def LevN (D T y : ℕ) : Finset ℕ := (arrSet T y).image (fun s => (lev D s).toNat)

/-- `y` has an unfilled level `l`. -/
def Unf (D T y l : ℕ) : Prop := 1 ≤ l ∧ l + 2 + y ≤ 2 * D ∧ l ∉ LevN D T y

/-- The site whose departure at level `l` would land on `y`. -/
def srcx (D y l : ℕ) : ℕ :=
  if (l + y) % 2 = 1 then (2 * D - 1 - l + y) / 2 else (2 * D - l - y) / 2

/-- The departure number of that departure. -/
def srck (D y l : ℕ) : ℕ :=
  if (l + y) % 2 = 1 then (2 * D - 1 - l - y) / 2 else (2 * D - l - y) / 2 + y

theorem src_spec {D y l : ℕ} (hy : 2 ≤ y) (hl : 1 ≤ l) (hly : l + 2 + y ≤ 2 * D) :
    1 ≤ srck D y l ∧ lvl D (srcx D y l) (srck D y l) = l ∧
      (srcx D y l - srck D y l) + (srck D y l - srcx D y l) = y ∧
      srck D y l + l ≤ cap D (srcx D y l) + 1 ∧ srcx D y l < 2 * D - 2 := by
  unfold srcx srck
  split_ifs with hp
  · refine ⟨by omega, ?_, by omega, ?_, by omega⟩
    · unfold lvl
      rw [if_pos (by omega)]
      push_cast
      omega
    · unfold cap; split_ifs <;> omega
  · refine ⟨by omega, ?_, by omega, ?_, by omega⟩
    · unfold lvl
      rw [if_neg (by omega)]
      push_cast
      omega
    · unfold cap; split_ifs <;> omega

variable {D T : ℕ}

/-- **The source of an unfilled level has a large deficit.** -/
theorem unf_df (y l : ℕ) (hy : 2 ≤ y) (hU : Unf D T y l) : l ≤ df D T (srcx D y l) := by
  obtain ⟨hl, hly, hnot⟩ := hU
  obtain ⟨hk, hlv, hland, hcap, -⟩ := src_spec hy hl hly
  by_contra hc
  unfold df at hc
  have hdep : srck D y l ≤ dep T (srcx D y l) := by omega
  obtain ⟨s, hs, hps, hds⟩ := dep_step_exists T (srcx D y l) (srck D y l - 1) (by omega)
  apply hnot
  unfold LevN arrSet
  rw [Finset.mem_image]
  refine ⟨s, ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hs, ?_⟩
    rw [pos_succ, hps, hds, show srck D y l - 1 + 1 = srck D y l by omega]
    exact hland
  · unfold lev
    rw [hps, hds, show srck D y l - 1 + 1 = srck D y l by omega, hlv]
    simp

theorem df_zero (h : AtRec D T) : df D T 0 = 0 := by
  have := dep_zero_ge h
  unfold df cap; rw [if_pos rfl]; omega

theorem df_one (h : AtRec D T) : df D T 1 = 0 := by
  have := dep_one h
  unfold df; rw [this]; simp

theorem df_D (h : AtRec D T) : df D T D = 0 := by
  have := dep_D_ge h
  have := h.1
  unfold df cap
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  omega

theorem df_low (h : AtRec D T) (x : ℕ) (hx1 : 1 ≤ x) (hx : x + 1 ≤ D) :
    df D T x + 2 * x + 2 ≤ 2 * D := by
  have := dep_ge_succ h x hx1 hx
  unfold df cap
  rw [if_neg (by omega), if_pos (by omega)]
  omega

theorem df_lt (h : AtRec D T) (x : ℕ) : df D T x < 2 * D := by
  have := h.1
  unfold df cap; split_ifs <;> omega

theorem df_big (h : AtRec D T) (x : ℕ) (hx : 2 * D - 2 ≤ x) : df D T x = 0 := by
  have := h.1
  unfold df cap; split_ifs <;> omega

theorem lev_nonneg (h : AtRec D T) (y : ℕ) (hy : 2 ≤ y) (s : ℕ) (hs : s ∈ arrSet T y) :
    0 ≤ lev D s := by
  simp only [arrSet, Finset.mem_filter, Finset.mem_range] at hs
  obtain ⟨-, hc⟩ := h.ac s hs.1
  rw [hs.2] at hc
  rcases hc with ⟨-, h1, h2, -⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩ <;> omega

theorem card_LevN (h : AtRec D T) (y : ℕ) (hy : 2 ≤ y) : (LevN D T y).card = dep T y := by
  unfold LevN
  rw [Finset.card_image_of_injOn, card_arrSet, arr_eq_dep h y (by omega) (by omega)]
  intro s hs s' hs' he
  have h1 := lev_nonneg h y hy s hs
  have h2 := lev_nonneg h y hy s' hs'
  have he' : lev D s = lev D s' := by
    have : ((lev D s).toNat : ℤ) = ((lev D s').toNat : ℤ) := by
      simp only at he; rw [he]
    rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
  exact lev_injOn T y hs hs' he'

theorem from_zero_mem (h : AtRec D T) (y : ℕ) (hy : 1 ≤ y) (hyD : y ≤ D) :
    2 * D - y ∈ LevN D T y := by
  have := dep_zero_ge h
  obtain ⟨s, hs, hps, hds⟩ := dep_step_exists T 0 (y - 1) (by omega)
  unfold LevN arrSet
  rw [Finset.mem_image]
  refine ⟨s, ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hs, ?_⟩
    rw [pos_succ, hps, hds]; omega
  · unfold lev lvl
    rw [hps, hds, if_neg (by omega)]
    rw [show y - 1 + 1 = y by omega]
    push_cast
    omega

/-- **Per-site count.** A site `y ≥ 2` has at least `df y` unfilled levels. -/
theorem count_unf (h : AtRec D T) (y : ℕ) (hy : y ∈ Finset.Icc 2 (2 * D - 3)) :
    df D T y ≤ ((Finset.Ico 1 (2 * D)).filter (Unf D T y)).card := by
  rw [Finset.mem_Icc] at hy
  have hsub : Finset.Icc 1 (2 * D - 2 - y) \ LevN D T y ⊆
      (Finset.Ico 1 (2 * D)).filter (Unf D T y) := by
    intro l hl
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hl
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hl.1.1, by omega⟩, hl.1.1, by omega, hl.2⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_sdiff_add_card_inter (Finset.Icc 1 (2 * D - 2 - y)) (LevN D T y)
  rw [Nat.card_Icc] at h2
  have h3 := card_LevN h y hy.1
  unfold df
  by_cases hyD : y ≤ D
  · have hm := from_zero_mem h y (by omega) hyD
    have hsub2 : Finset.Icc 1 (2 * D - 2 - y) ∩ LevN D T y ⊆ (LevN D T y).erase (2 * D - y) := by
      intro l hl
      rw [Finset.mem_inter, Finset.mem_Icc] at hl
      rw [Finset.mem_erase]
      exact ⟨by omega, hl.2⟩
    have h4 := Finset.card_le_card hsub2
    rw [Finset.card_erase_of_mem hm] at h4
    have h5 : 1 ≤ (LevN D T y).card := Finset.card_pos.2 ⟨_, hm⟩
    unfold cap
    split_ifs <;> omega
  · have h4 := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.Icc 1 (2 * D - 2 - y))
      (s₂ := LevN D T y))
    unfold cap
    split_ifs <;> omega

theorem src_mem (h : AtRec D T) (y l : ℕ) (hy : 2 ≤ y) (hl : 1 ≤ l) (hU : Unf D T y l) :
    srcx D y l ∈ Finset.Icc 2 (2 * D - 3) := by
  have h1 := unf_df y l hy hU
  have h0 := df_zero h
  have h1' := df_one h
  rw [Finset.mem_Icc]
  constructor
  · by_contra hc
    interval_cases hx : srcx D y l <;> omega
  · by_contra hc
    have := df_big h (srcx D y l) (by omega)
    omega

theorem src_inj (y y' l : ℕ) (hy : 2 ≤ y) (hy' : 2 ≤ y') (hl : 1 ≤ l)
    (hly : l + 2 + y ≤ 2 * D) (hly' : l + 2 + y' ≤ 2 * D)
    (he : srcx D y l = srcx D y' l) : y = y' := by
  unfold srcx at he
  split_ifs at he <;> omega

/-- **Surjectivity of the level maps.** -/
theorem level_surj' (h : AtRec D T) (l : ℕ) (hl : 1 ≤ l) (x : ℕ) (hx : l ≤ df D T x) :
    ∃ y, 2 ≤ y ∧ Unf D T y l ∧ l ≤ df D T y ∧ srcx D y l = x := by
  have hxS : x ∈ Finset.Icc 2 (2 * D - 3) := by
    rw [Finset.mem_Icc]
    have h0 := df_zero h
    have h1 := df_one h
    constructor
    · by_contra hc
      interval_cases x <;> omega
    · by_contra hc
      have := df_big h x (by omega)
      omega
  obtain ⟨y, hy, hU, hd, he⟩ := level_surj (Finset.Icc 2 (2 * D - 3)) (2 * D) (Unf D T) (df D T)
    (srcx D) (fun y _ => df_lt h y) (fun y hy => count_unf h y hy)
    (fun l hl y hy hU => by
      rw [Finset.mem_Icc] at hy
      exact ⟨src_mem h y l hy.1 hl hU, unf_df y l hy.1 hU⟩)
    (fun l hl y hy y' hy' hU hU' he => by
      rw [Finset.mem_Icc] at hy hy'
      exact src_inj y y' l hy.1 hy'.1 hl hU.2.1 hU'.2.1 he)
    l hl x hxS hx
  rw [Finset.mem_Icc] at hy
  exact ⟨y, hy.1, hU, hd, he⟩

/-- **Closure, low sites.** A site `x ≤ D - 1` with deficit `≥ l` sends its level-`l` departure
(an up move) to a site with deficit `≥ l`. -/
theorem close_low (h : AtRec D T) (l x : ℕ) (hl : 1 ≤ l) (hx : l ≤ df D T x) (hxD : x + 1 ≤ D) :
    2 * x + l + 2 ≤ 2 * D ∧ l ≤ df D T (2 * D - l - 2 * x) := by
  have hx1 : 1 ≤ x := by
    by_contra hc
    have := df_zero h
    interval_cases x; omega
  have hlow := df_low h x hx1 hxD
  refine ⟨by omega, ?_⟩
  obtain ⟨y, hy, hU, hd, he⟩ := level_surj' h l hl x hx
  have hU' := hU
  obtain ⟨-, hly, -⟩ := hU'
  unfold srcx at he
  split_ifs at he with hp
  · omega
  · rwa [show 2 * D - l - 2 * x = y by omega]

/-- **Closure, high sites.** A site `x ≥ D + 1` with deficit `≥ l` sends its level-`l`
departure (a down move) to a site with deficit `≥ l`. -/
theorem close_high (h : AtRec D T) (l x : ℕ) (hl : 1 ≤ l) (hx : l ≤ df D T x) (hxD : D + 1 ≤ x) :
    l ≤ df D T (2 * x + l + 1 - 2 * D) := by
  obtain ⟨y, hy, hU, hd, he⟩ := level_surj' h l hl x hx
  have hU' := hU
  obtain ⟨-, hly, -⟩ := hU'
  unfold srcx at he
  split_ifs at he with hp
  · rwa [show 2 * x + l + 1 - 2 * D = y by omega]
  · omega

/-- **Run doubling.** A run of `w` consecutive sites with deficit `≥ l` (`l ≥ 2`) gives a run
of `2 w` consecutive sites with deficit `≥ l - 1`. -/
theorem run_double (h : AtRec D T) (l P w : ℕ) (hl : 2 ≤ l) (hw : 1 ≤ w)
    (hrun : ∀ i, i < w → l ≤ df D T (P + i)) :
    ∃ Q, ∀ j, j < 2 * w → l - 1 ≤ df D T (Q + j) := by
  have hDD := df_D h
  have hside : P + w ≤ D ∨ D + 1 ≤ P := by
    by_contra hc
    have := hrun (D - P) (by omega)
    rw [show P + (D - P) = D by omega] at this
    omega
  rcases hside with hlow | hhigh
  · have hbnd := (close_low h l (P + (w - 1)) (by omega) (hrun (w - 1) (by omega)) (by omega)).1
    refine ⟨2 * D - l - 2 * P - 2 * w + 2, fun j hj => ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
    have hi' : i < w := by omega
    have hx := hrun (w - 1 - i) (by omega)
    have hx' : l - 1 ≤ df D T (P + (w - 1 - i)) := by omega
    rcases hi with rfl | rfl
    · obtain ⟨hb, hc⟩ := close_low h l (P + (w - 1 - i)) (by omega) hx (by omega)
      have e : 2 * D - l - 2 * P - 2 * w + 2 + 2 * i = 2 * D - l - 2 * (P + (w - 1 - i)) := by
        omega
      rw [e]; omega
    · obtain ⟨hb, hc⟩ := close_low h (l - 1) (P + (w - 1 - i)) (by omega) hx' (by omega)
      have hb' := (close_low h l (P + (w - 1 - i)) (by omega) hx (by omega)).1
      have e : 2 * D - l - 2 * P - 2 * w + 2 + (2 * i + 1) =
          2 * D - (l - 1) - 2 * (P + (w - 1 - i)) := by
        omega
      rw [e]; exact hc
  · refine ⟨2 * P + l - 2 * D, fun j hj => ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
    have hi' : i < w := by omega
    have hx := hrun i hi'
    have hx' : l - 1 ≤ df D T (P + i) := by omega
    rcases hi with rfl | rfl
    · have hc := close_high h (l - 1) (P + i) (by omega) hx' (by omega)
      have e : 2 * P + l - 2 * D + 2 * i = 2 * (P + i) + (l - 1) + 1 - 2 * D := by omega
      rw [e]; exact hc
    · have hc := close_high h l (P + i) (by omega) hx (by omega)
      have e : 2 * P + l - 2 * D + (2 * i + 1) = 2 * (P + i) + l + 1 - 2 * D := by omega
      rw [e]; omega

/-- A site with deficit `≥ l + j` forces a run of `2 ^ j` sites with deficit `≥ l`. -/
theorem run_pow (h : AtRec D T) : ∀ j l x, 1 ≤ l → l + j ≤ df D T x →
    ∃ Q, ∀ i, i < 2 ^ j → l ≤ df D T (Q + i) := by
  intro j
  induction j with
  | zero =>
    intro l x hl hx
    refine ⟨x, fun i hi => ?_⟩
    rw [pow_zero] at hi
    rw [show i = 0 by omega, add_zero]
    omega
  | succ j ih =>
    intro l x hl hx
    obtain ⟨Q, hQ⟩ := ih (l + 1) x (by omega) (by omega)
    obtain ⟨Q', hQ'⟩ := run_double h (l + 1) Q (2 ^ j) (by omega) (Nat.one_le_two_pow) hQ
    refine ⟨Q', fun i hi => ?_⟩
    have := hQ' i (by rw [pow_succ] at hi; omega)
    simpa using this

/-- **Logarithmic deficits.** At an even record every site has deficit at most `log₂ D + 1`. -/
theorem df_le_log (h : AtRec D T) (x : ℕ) : df D T x ≤ Nat.log 2 D + 1 := by
  by_contra hc
  obtain ⟨Q, hQ⟩ := run_pow h (Nat.log 2 D + 1) 1 x le_rfl (by omega)
  have hbig : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have hD := h.1
  have h0 := df_zero h
  have h1 := df_one h
  have hDD := df_D h
  have hD1 := df_low h (D - 1) (by omega) (by omega)
  generalize hw : 2 ^ (Nat.log 2 D + 1) = w at hQ hbig
  -- the run avoids `D - 1`, `D`, and stays in `[2, 2 D - 3]`
  have hA : ∀ i, i < w → Q + i ≠ D - 1 ∧ Q + i ≠ D ∧ 2 ≤ Q + i ∧ Q + i ≤ 2 * D - 3 := by
    intro i hi
    have := hQ i hi
    refine ⟨fun he => by rw [he] at this; omega, fun he => by rw [he] at this; omega, ?_, ?_⟩
    · by_contra hc'
      interval_cases hq : Q + i <;> omega
    · by_contra hc'
      have := df_big h (Q + i) (by omega)
      omega
  have h0' := hA 0 (by omega)
  have hl' := hA (w - 1) (by omega)
  rcases Nat.lt_or_ge Q (D - 1) with hq | hq
  · -- the run lies in `[2, D - 2]`
    have : Q + (w - 1) < D - 1 := by
      by_contra hc'
      have := (hA (D - 1 - Q) (by omega)).1
      exact this (by omega)
    omega
  · omega

/-- **Total deficit.** -/
theorem time_lower (h : AtRec D T) :
    ∑ x ∈ Finset.range (2 * D - 2), cap D x ≤ T + (2 * D - 2) * (Nat.log 2 D + 1) := by
  have hsum := sum_dep T (2 * D - 2) (fun s hs => by have := h.pos_lt s (by omega); omega)
  have hle : ∀ x ∈ Finset.range (2 * D - 2), cap D x ≤ dep T x + (Nat.log 2 D + 1) := by
    intro x _
    have := df_le_log h x
    unfold df at this
    omega
  have := Finset.sum_le_sum hle
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  exact this

end OeisA358338
