import OeisProofs.A358338_ConstantBound.Pairs

/-!
# A358338: the total deficit at an even record

`Sl D T l` is the set of sites with deficit `≥ l`, and `Bl D T l ⊆ Sl D T l` the sites of
`Sl D T l` whose level-`l` partner is also in `Sl D T l` (sites lying in "full pairs").

* `halving` : `2 |S_l| ≤ |S_{l-1}| + |B_l|` for `l ≥ 2` (pair closure: the partner map sends
  `S_l \ B_l` injectively into `S_{l-1} \ S_l`).
* `layer_cake` : `Σ_x df x = Σ_{l ≥ 1} |S_l|`.
* `df_total` : `Σ_x df x ≤ 2 |S_1| + Σ_{l ≥ 2} |B_l|`.
* `time_lower_pairs` : `Σ cap ≤ T + 3 (2 D - 2) + Σ_{l ≥ 3} |B_l|`.
-/

namespace OeisA358338

open Classical Finset

variable {D T : ℕ}

/-- Sites with deficit `≥ l`. -/
noncomputable def Sl (D T l : ℕ) : Finset ℕ := (range (2 * D - 2)).filter (fun x => l ≤ df D T x)

/-- Sites of `Sl D T l` whose level-`l` partner is also in `Sl D T l`. -/
noncomputable def Bl (D T l : ℕ) : Finset ℕ := (Sl D T l).filter (fun y => l ≤ df D T (pt l y))

theorem mem_Sl {l x : ℕ} : x ∈ Sl D T l ↔ x < 2 * D - 2 ∧ l ≤ df D T x := by
  unfold Sl; rw [mem_filter, mem_range]

theorem Sl_mono (l : ℕ) : Sl D T (l + 1) ⊆ Sl D T l := by
  intro x hx
  rw [mem_Sl] at hx ⊢
  omega

theorem card_Sl_le (l : ℕ) : (Sl D T l).card ≤ 2 * D - 2 :=
  (card_filter_le _ _).trans (by rw [card_range])

theorem card_Bl_le (l : ℕ) : (Bl D T l).card ≤ 2 * D - 2 :=
  (card_filter_le _ _).trans (card_Sl_le l)

/-- **Halving with defect.** -/
theorem halving (h : AtRec D T) (l : ℕ) (hl : 2 ≤ l) :
    2 * (Sl D T l).card ≤ (Sl D T (l - 1)).card + (Bl D T l).card := by
  set A := (Sl D T l).filter (fun y => ¬ l ≤ df D T (pt l y)) with hA
  have hAB : (Bl D T l).card + A.card = (Sl D T l).card :=
    card_filter_add_card_filter_not _
  have hsub : Sl D T l ⊆ Sl D T (l - 1) := by
    have := Sl_mono (D := D) (T := T) (l - 1)
    rwa [show l - 1 + 1 = l by omega] at this
  have hmaps : ∀ y ∈ A, pt l y ∈ Sl D T (l - 1) \ Sl D T l := by
    intro y hy
    rw [hA, mem_filter, mem_Sl] at hy
    have hpc := pair_closure h l y hl hy.1.2
    rw [mem_sdiff, mem_Sl, mem_Sl]
    refine ⟨⟨?_, hpc⟩, fun hc => hy.2 hc.2⟩
    by_contra hc
    have := df_big h (pt l y) (by omega)
    omega
  have hinj : Set.InjOn (pt l) (A : Set ℕ) := by
    intro y hy y' hy' he
    simp only [hA, coe_filter, Set.mem_ofPred_eq, mem_Sl] at hy hy'
    have h1 : 1 ≤ y := by
      by_contra hc; have := df_zero h; rw [show y = 0 by omega] at hy; omega
    have h1' : 1 ≤ y' := by
      by_contra hc; have := df_zero h; rw [show y' = 0 by omega] at hy'; omega
    rw [← pt_pt l y h1, ← pt_pt l y' h1', he]
  have hcard := card_le_card_of_injOn (pt l) hmaps hinj
  rw [card_sdiff_of_subset hsub] at hcard
  have := card_le_card hsub
  omega

/-- **Layer cake.** -/
theorem layer_cake (h : AtRec D T) :
    ∑ x ∈ range (2 * D - 2), df D T x = ∑ l ∈ Ico 1 (2 * D), (Sl D T l).card := by
  have e : ∀ x ∈ range (2 * D - 2), df D T x =
      ((Ico 1 (2 * D)).filter (fun l => l ≤ df D T x)).card := by
    intro x _
    rw [card_filter_le_Ico 1 (2 * D) (df D T x) (df_lt h x)]
    omega
  rw [sum_congr rfl e]
  exact sum_card_filter_comm' (range (2 * D - 2)) (Ico 1 (2 * D)) (fun x l => l ≤ df D T x)

theorem sum_Sl_le (h : AtRec D T) (K : ℕ) (hK : 2 ≤ K) :
    ∑ l ∈ Ico 1 K, (Sl D T l).card + (Sl D T (K - 1)).card ≤
      2 * (Sl D T 1).card + ∑ l ∈ Ico 2 K, (Bl D T l).card := by
  induction K, hK using Nat.le_induction with
  | base => simp; omega
  | succ K hK ih =>
    rw [sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega),
      show K + 1 - 1 = K by omega]
    have := halving h K hK
    omega

/-- **Total deficit.** -/
theorem df_total (h : AtRec D T) :
    ∑ x ∈ range (2 * D - 2), df D T x ≤
      2 * (Sl D T 1).card + ∑ l ∈ Ico 2 (2 * D), (Bl D T l).card := by
  rw [layer_cake h]
  have := sum_Sl_le h (2 * D) (by have := h.1; omega)
  omega

/-- The capacity sum is the time plus the total deficit. -/
theorem sum_cap_eq (h : AtRec D T) :
    ∑ x ∈ range (2 * D - 2), cap D x = T + ∑ x ∈ range (2 * D - 2), df D T x := by
  have hsum := sum_dep T (2 * D - 2) (fun s hs => by have := h.pos_lt s (by omega); omega)
  have e : ∑ x ∈ range (2 * D - 2), cap D x =
      ∑ x ∈ range (2 * D - 2), (dep T x + df D T x) := by
    apply sum_congr rfl
    intro x hx
    rw [mem_range] at hx
    have := dep_le_cap' h x hx
    unfold df
    omega
  rw [e, sum_add_distrib, hsum]

/-- **Time of an even record, up to the full pairs at levels `≥ 3`.** -/
theorem time_lower_pairs (h : AtRec D T) :
    ∑ x ∈ range (2 * D - 2), cap D x ≤
      T + 3 * (2 * D - 2) + ∑ l ∈ Ico 3 (2 * D), (Bl D T l).card := by
  rw [sum_cap_eq h]
  have h1 := df_total h
  have hD := h.1
  rw [sum_eq_sum_Ico_succ_bot (by omega : 2 < 2 * D)] at h1
  simp only [Nat.reduceAdd] at h1
  have h2 := card_Sl_le (D := D) (T := T) 1
  have h3 := card_Bl_le (D := D) (T := T) 2
  omega

end OeisA358338
