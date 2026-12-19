import OeisProofs.A358338_Growth.Deficit

/-!
# A358338: the pair-closure of the deficit levels at an even record

At an even record (`AtRec D T`) write `S_l = {x : l ≤ df D T x}`.  The level-`l` landing map
permutes `S_l` (`Deficit.lean`).  Here we prove the converse step (the *source* of a site of
`S_l` lies in `S_l`) and deduce the **pair closure**: for `l ≥ 2`, if `y ∈ S_l` then its
level-`l` partner `pt l y` (`y + 1` if `y ≡ l mod 2`, else `y - 1`) lies in `S_{l-1}`.
-/

namespace OeisA358338

open Classical

variable {D T : ℕ}

/-- Unfilled levels are exactly the levels `1, …, df y` (instance of `Comb.unfilled_iff`). -/
theorem unf_iff (h : AtRec D T) (y : ℕ) (hy : y ∈ Finset.Icc 2 (2 * D - 3)) (l : ℕ)
    (hl : 1 ≤ l) (hlD : l < 2 * D) : Unf D T y l ↔ l ≤ df D T y :=
  unfilled_iff (Finset.Icc 2 (2 * D - 3)) (2 * D) (Unf D T) (df D T)
    (srcx D) (fun y _ => df_lt h y) (fun y hy => count_unf h y hy)
    (fun l hl y hy hU => by
      rw [Finset.mem_Icc] at hy
      exact ⟨src_mem h y l hy.1 hl hU, unf_df y l hy.1 hU⟩)
    (fun l hl y hy y' hy' hU hU' he => by
      rw [Finset.mem_Icc] at hy hy'
      exact src_inj y y' l hy.1 hy'.1 hl hU.2.1 hU'.2.1 he) y hy l hl hlD

/-- A site with positive deficit lies in `[2, 2 D - 3]`. -/
theorem mem_Icc_of_df (h : AtRec D T) (y : ℕ) (hd : 1 ≤ df D T y) :
    y ∈ Finset.Icc 2 (2 * D - 3) := by
  rw [Finset.mem_Icc]
  have h0 := df_zero h
  have h1 := df_one h
  constructor
  · by_contra hc
    interval_cases y <;> omega
  · by_contra hc
    have := df_big h y (by omega)
    omega

/-- **Sources.** If `y` has deficit `≥ l`, so does the source of its level-`l` slot. -/
theorem src_df (h : AtRec D T) (l y : ℕ) (hl : 1 ≤ l) (hd : l ≤ df D T y) :
    Unf D T y l ∧ l ≤ df D T (srcx D y l) := by
  have hy := mem_Icc_of_df h y (by omega)
  have hU := (unf_iff h y hy l hl (lt_of_le_of_lt hd (df_lt h y))).2 hd
  rw [Finset.mem_Icc] at hy
  exact ⟨hU, unf_df y l hy.1 hU⟩

/-- The level-`l` partner of a site. -/
def pt (l y : ℕ) : ℕ := if (l + y) % 2 = 0 then y + 1 else y - 1

theorem pt_pt (l y : ℕ) (hy : 1 ≤ y) : pt l (pt l y) = y := by
  unfold pt
  split_ifs <;> omega

theorem pt_le (l y : ℕ) : pt l y ≤ y + 1 := by
  unfold pt; split_ifs <;> omega

/-- **Pair closure.** For `l ≥ 2`, the partner of a site with deficit `≥ l` has deficit
`≥ l - 1`. -/
theorem pair_closure (h : AtRec D T) (l y : ℕ) (hl : 2 ≤ l) (hd : l ≤ df D T y) :
    l - 1 ≤ df D T (pt l y) := by
  obtain ⟨hU, hx⟩ := src_df h l y (by omega) hd
  obtain ⟨-, hly, -⟩ := hU
  have hy := mem_Icc_of_df h y (by omega)
  rw [Finset.mem_Icc] at hy
  have hDD := df_D h
  have hx' : l - 1 ≤ df D T (srcx D y l) := by omega
  unfold pt
  unfold srcx at hx hx'
  split_ifs with hp
  · -- `y ≡ l`: the source is a low site, `y = 2 D - l - 2 x`
    split_ifs at hx hx' with hq
    · omega
    set x := (2 * D - l - y) / 2 with hxdef
    obtain ⟨-, hc⟩ := close_low h (l - 1) x (by omega) hx' (by omega)
    rwa [show 2 * D - (l - 1) - 2 * x = y + 1 by omega] at hc
  · -- `y ≢ l`: the source is a high site, `y = 2 x + 1 + l - 2 D`
    split_ifs at hx hx' with hq
    swap
    · omega
    set x := (2 * D - 1 - l + y) / 2 with hxdef
    have hxD : D + 1 ≤ x := by
      by_contra hc
      rcases Nat.lt_or_ge x D with hlt | hge
      · have := df_low h x (by omega) (by omega)
        omega
      · have : x = D := by omega
        rw [this] at hx
        omega
    have hc := close_high h (l - 1) x (by omega) hx' hxD
    rwa [show 2 * x + (l - 1) + 1 - 2 * D = y - 1 by omega] at hc

end OeisA358338
