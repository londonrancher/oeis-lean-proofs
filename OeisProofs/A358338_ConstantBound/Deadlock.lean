import OeisProofs.A358338_ConstantBound.Pairs

/-!
# A358338: the deficit sets at an even record are maximal (a deadlock argument)

Let `Z` be a finite set of sites, closed under the level-`l` source map `srcx D · l`, lying in
the regular range, and with all deficits `≥ l - 1`.  Then all deficits on `Z` are `≥ l`.

Proof: otherwise some site of `Z` made its level-`l` departure before `T`; take the earliest
such departure, from `x₀` at time `τ`.  At time `τ` the site `x₀` makes its
`(cap x₀ - l + 1)`-th departure, so it has received `cap x₀ - l + 1` arrivals with distinct
levels.  But its arrival levels `1, …, l - 1` are never filled (its deficit is `≥ l - 1`), and
its level-`l` arrival comes from the level-`l` departure of `srcx x₀ ∈ Z`, which happens after
`τ`.  Only `cap x₀ - l` levels remain: contradiction.
-/

namespace OeisA358338

open Classical Finset

variable {D T : ℕ}

/-- A jump landing on `y` at level `l ≥ 1` is the `srck`-th departure of `srcx`. -/
theorem src_unique (l y s : ℕ) (hp : pos (s + 1) = y) (hlev : lev D s = l) :
    pos s = srcx D y l ∧ dep s (pos s) + 1 = srck D y l := by
  have hf := step_facts D s
  unfold srcx srck
  rcases hf with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · rw [hp] at h3
    rw [hlev] at h4
    split_ifs with hq <;> omega
  · rw [hp] at h2
    rw [hlev] at h3
    split_ifs with hq <;> omega

/-- Regular range for level `l`. -/
def DomL (D l x : ℕ) : Prop := 2 ≤ x ∧ x ≠ D ∧ l + 2 + x ≤ 2 * D

/-- In the regular range, the level-`l` slot of `y` is filled by the `(cap - l + 1)`-th
departure of its source. -/
theorem srck_reg (h : AtRec D T) (l y : ℕ) (hl : 1 ≤ l) (hy : DomL D l y)
    (hx : DomL D l (srcx D y l)) (hxd : l - 1 ≤ df D T (srcx D y l)) :
    srck D y l + l = cap D (srcx D y l) + 1 := by
  obtain ⟨hy2, -, hly⟩ := hy
  obtain ⟨hx2, hxD, -⟩ := hx
  unfold srcx at hx2 hxD hxd
  unfold srcx srck
  split_ifs with hq
  · rw [if_pos hq] at hx2 hxD hxd
    set x := (2 * D - 1 - l + y) / 2 with hxdef
    rcases Nat.lt_or_ge x D with hlt | hge
    · have := df_low h x (by omega) (by omega)
      omega
    · unfold cap
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      omega
  · rw [if_neg hq] at hx2 hxD hxd
    unfold cap
    rw [if_neg (by omega), if_pos (by omega)]
    omega

/-- **Deadlock / maximality.** -/
theorem df_of_closed (h : AtRec D T) (l : ℕ) (hl : 1 ≤ l) (Z : Finset ℕ)
    (hdom : ∀ x ∈ Z, DomL D l x) (hprev : ∀ x ∈ Z, l - 1 ≤ df D T x)
    (hcl : ∀ x ∈ Z, srcx D x l ∈ Z) : ∀ x ∈ Z, l ≤ df D T x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨xb, hxbZ, hxb⟩ := hcon
  -- the predicate "some site of `Z` makes its level-`l` departure at time `s`"
  have hex : ∃ s, s < T ∧ ∃ x ∈ Z, pos s = x ∧ dep s x + l = cap D x := by
    obtain ⟨h2, hD', hlx⟩ := hdom xb hxbZ
    have hle := dep_le_cap' h xb (by omega)
    have hcap : l ≤ cap D xb := by unfold cap; split_ifs <;> omega
    have hpv := hprev xb hxbZ
    unfold df at hxb hpv
    obtain ⟨s, hs, hps, hds⟩ := dep_step_exists T xb (cap D xb - l) (by omega)
    exact ⟨s, hs, xb, hxbZ, hps, by omega⟩
  obtain ⟨τ, ⟨hτT, x0, hx0Z, hpx0, hdx0⟩, hmin⟩ : ∃ τ,
      (τ < T ∧ ∃ x ∈ Z, pos τ = x ∧ dep τ x + l = cap D x) ∧
      ∀ s, s < τ → ¬ (s < T ∧ ∃ x ∈ Z, pos s = x ∧ dep s x + l = cap D x) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  obtain ⟨hx02, hx0D, hlx0⟩ := hdom x0 hx0Z
  have hx0I : x0 ∈ Icc 2 (2 * D - 3) := by rw [mem_Icc]; omega
  -- levels of the arrivals at `x0` before `τ`
  set A := arrSet τ x0 with hA
  have hAT : ∀ s ∈ A, s < τ ∧ s < T ∧ pos (s + 1) = x0 := by
    intro s hs
    simp only [hA, arrSet, mem_filter, mem_range] at hs
    exact ⟨hs.1, by omega, hs.2⟩
  have hsub : A.image (fun s => (lev D s).toNat) ⊆
      Icc (l + 1) (2 * D - 2 - x0) ∪ (if x0 ≤ D then {2 * D - x0} else ∅) := by
    intro l' hl'
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hl'
    obtain ⟨hsτ, hsT, hps⟩ := hAT s hs
    obtain ⟨-, hc⟩ := h.ac s hsT
    rw [hps] at hc
    rw [mem_union]
    rcases hc with ⟨-, h1, h2, -⟩ | ⟨h1, -⟩ | ⟨-, h1, h2, -⟩
    · right
      rw [if_pos h2, mem_singleton]
      omega
    · omega
    · left
      rw [mem_Icc]
      refine ⟨?_, by omega⟩
      by_contra hlt
      have hlt' : (lev D s).toNat ≤ l := by omega
      rcases Nat.lt_or_ge (lev D s).toNat l with hlt2 | hge2
      · -- a level below `l`: unfilled at `T`
        have hU := (unf_iff h x0 hx0I (lev D s).toNat (by omega) (by omega)).2
          (by have := hprev x0 hx0Z; omega)
        apply hU.2.2
        unfold LevN
        rw [mem_image]
        refine ⟨s, ?_, rfl⟩
        simp only [arrSet, mem_filter, mem_range]
        exact ⟨hsT, hps⟩
      · -- level exactly `l`: an earlier level-`l` departure in `Z`
        have hll : lev D s = (l : ℤ) := by omega
        obtain ⟨hsrc, hk⟩ := src_unique l x0 s hps hll
        have hx1Z := hcl x0 hx0Z
        have hreg := srck_reg h l x0 hl (hdom x0 hx0Z) (hdom _ hx1Z) (hprev _ hx1Z)
        apply hmin s hsτ
        refine ⟨hsT, srcx D x0 l, hx1Z, hsrc, ?_⟩
        rw [← hsrc]
        rw [← hsrc] at hreg
        omega
  have hinj : Set.InjOn (fun s => (lev D s).toNat) (A : Set ℕ) := by
    intro s hs s' hs' he
    have h1 := hAT s hs
    have h2 := hAT s' hs'
    have n1 := lev_nonneg h x0 hx02 s (by simp only [arrSet, mem_filter, mem_range]; exact ⟨h1.2.1, h1.2.2⟩)
    have n2 := lev_nonneg h x0 hx02 s' (by simp only [arrSet, mem_filter, mem_range]; exact ⟨h2.2.1, h2.2.2⟩)
    have he' : lev D s = lev D s' := by simp only at he; omega
    exact lev_inj D s s' (by rw [h1.2.2, h2.2.2]) he'
  have hcard : A.card ≤ (2 * D - 2 - x0 + 1 - (l + 1)) + (if x0 ≤ D then 1 else 0) := by
    calc A.card = (A.image (fun s => (lev D s).toNat)).card := (card_image_of_injOn hinj).symm
      _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ = _ := by rw [Nat.card_Icc]; split_ifs <;> simp
  -- `A` has `dep τ x0 + 1` elements
  have harr := arr_add τ x0
  rw [if_neg (by omega), dep_succ, if_pos hpx0, add_zero] at harr
  have hAc : A.card = arr τ x0 := card_arrSet τ x0
  have hcapx : cap D x0 = (2 * D - 2 - x0) + (if x0 ≤ D then 1 else 0) := by
    unfold cap; split_ifs <;> omega
  split_ifs at hcard hcapx <;> omega

end OeisA358338
