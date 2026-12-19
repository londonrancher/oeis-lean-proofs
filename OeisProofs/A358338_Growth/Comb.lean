import Mathlib.Tactic

/-!
# A counting lemma: injective level maps force the unfilled levels to be an initial segment

`S` is a finite set of sites; each site `y` has a set of *unfilled levels* `{l : U y l}`
(all `≥ 1`) and a *deficit* `d y`.  Assume that each site has at least `d y` unfilled levels
below `Lmax`, and that for every level `l` there is an injective map from the sites with an
unfilled level `l` to the sites with deficit `≥ l`.  Then double counting forces, for every
site, the unfilled levels to be exactly `1, …, d y`, and the level maps to be bijections of
`{y : l ≤ d y}`.
-/

namespace OeisA358338

theorem sum_card_filter_comm' {α β : Type*} (s : Finset α) (t : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ a ∈ s, (t.filter (fun b => P a b)).card = ∑ b ∈ t, (s.filter (fun a => P a b)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem card_filter_le_Ico (L Lmax d : ℕ) (hd : d < Lmax) :
    ((Finset.Ico L Lmax).filter (fun l => l ≤ d)).card = d + 1 - L := by
  have : (Finset.Ico L Lmax).filter (fun l => l ≤ d) = Finset.Icc L d := by
    ext l; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [this, Nat.card_Icc]

theorem card_filter_Ico_split (P : ℕ → Prop) [DecidablePred P] (L Lmax : ℕ) :
    ((Finset.Ico 1 Lmax).filter P).card ≤ ((Finset.Ico L Lmax).filter P).card + (L - 1) := by
  have hsub : (Finset.Ico 1 Lmax).filter P ⊆ ((Finset.Ico L Lmax).filter P) ∪ Finset.Ico 1 L := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union] at hl ⊢
    by_cases h : L ≤ l
    · left; exact ⟨⟨h, hl.1.2⟩, hl.2⟩
    · right; omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ = _ := by rw [Nat.card_Ico]

theorem card_filter_Ico_succ (P : ℕ → Prop) [DecidablePred P] (l Lmax : ℕ) (hl : l < Lmax) :
    ((Finset.Ico l Lmax).filter P).card =
      ((Finset.Ico (l + 1) Lmax).filter P).card + (if P l then 1 else 0) := by
  have e : Finset.Ico l Lmax = insert l (Finset.Ico (l + 1) Lmax) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  rw [e, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · simp

/-- **Initial segments.** -/
theorem unfilled_iff (S : Finset ℕ) (Lmax : ℕ) (U : ℕ → ℕ → Prop) [∀ y l, Decidable (U y l)]
    (d : ℕ → ℕ)
    (f : ℕ → ℕ → ℕ) (hd : ∀ y ∈ S, d y < Lmax)
    (hcount : ∀ y ∈ S, d y ≤ ((Finset.Ico 1 Lmax).filter (U y)).card)
    (hmap : ∀ l, 1 ≤ l → ∀ y ∈ S, U y l → f y l ∈ S ∧ l ≤ d (f y l))
    (hinj : ∀ l, 1 ≤ l → ∀ y ∈ S, ∀ y' ∈ S, U y l → U y' l → f y l = f y' l → y = y') :
    ∀ y ∈ S, ∀ l, 1 ≤ l → l < Lmax → (U y l ↔ l ≤ d y) := by
  -- per-level inequality
  have hlev : ∀ l, 1 ≤ l → (S.filter (fun y => U y l)).card ≤ (S.filter (fun y => l ≤ d y)).card := by
    intro l hl
    apply Finset.card_le_card_of_injOn (fun y => f y l)
    · intro y hy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      exact hmap l hl y hy.1 hy.2
    · intro y hy y' hy' he
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy hy'
      exact hinj l hl y hy.1 y' hy'.1 hy.2 hy'.2 he
  -- per-site inequality
  have hsite : ∀ L, 1 ≤ L → L ≤ Lmax → ∀ y ∈ S,
      ((Finset.Ico L Lmax).filter (fun l => l ≤ d y)).card ≤
        ((Finset.Ico L Lmax).filter (U y)).card := by
    intro L hL hL' y hy
    rw [card_filter_le_Ico L Lmax (d y) (hd y hy)]
    have h1 := hcount y hy
    have h2 := card_filter_Ico_split (U y) L Lmax
    omega
  -- equality of the per-site counts
  have heq : ∀ L, 1 ≤ L → L ≤ Lmax → ∀ y ∈ S,
      ((Finset.Ico L Lmax).filter (fun l => l ≤ d y)).card =
        ((Finset.Ico L Lmax).filter (U y)).card := by
    intro L hL hL'
    have hsum : ∑ y ∈ S, ((Finset.Ico L Lmax).filter (U y)).card ≤
        ∑ y ∈ S, ((Finset.Ico L Lmax).filter (fun l => l ≤ d y)).card := by
      calc ∑ y ∈ S, ((Finset.Ico L Lmax).filter (U y)).card
          = ∑ l ∈ Finset.Ico L Lmax, (S.filter (fun y => U y l)).card :=
            sum_card_filter_comm' S (Finset.Ico L Lmax) (fun y l => U y l)
        _ ≤ ∑ l ∈ Finset.Ico L Lmax, (S.filter (fun y => l ≤ d y)).card := by
            apply Finset.sum_le_sum
            intro l hl
            rw [Finset.mem_Ico] at hl
            exact hlev l (by omega)
        _ = _ := (sum_card_filter_comm' S (Finset.Ico L Lmax) (fun y l => l ≤ d y)).symm
    have hle : ∀ y ∈ S, ((Finset.Ico L Lmax).filter (fun l => l ≤ d y)).card ≤
        ((Finset.Ico L Lmax).filter (U y)).card := hsite L hL hL'
    have := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) hsum)
    exact this
  intro y hy l hl hlL
  have e1 := heq l hl (by omega) y hy
  have e2 := heq (l + 1) (by omega) (by omega) y hy
  rw [card_filter_Ico_succ (fun l => l ≤ d y) l Lmax hlL,
    card_filter_Ico_succ (U y) l Lmax hlL] at e1
  constructor
  · intro hU
    by_contra hc
    rw [if_pos hU, if_neg hc] at e1
    omega
  · intro hc
    by_contra hU
    rw [if_neg hU, if_pos hc] at e1
    omega

/-- **Bijectivity.** Under the same hypotheses, every site with deficit `≥ l` is the image of
a site with deficit `≥ l` and an unfilled level `l`. -/
theorem level_surj (S : Finset ℕ) (Lmax : ℕ) (U : ℕ → ℕ → Prop) [∀ y l, Decidable (U y l)]
    (d : ℕ → ℕ)
    (f : ℕ → ℕ → ℕ) (hd : ∀ y ∈ S, d y < Lmax)
    (hcount : ∀ y ∈ S, d y ≤ ((Finset.Ico 1 Lmax).filter (U y)).card)
    (hmap : ∀ l, 1 ≤ l → ∀ y ∈ S, U y l → f y l ∈ S ∧ l ≤ d (f y l))
    (hinj : ∀ l, 1 ≤ l → ∀ y ∈ S, ∀ y' ∈ S, U y l → U y' l → f y l = f y' l → y = y')
    (l : ℕ) (hl : 1 ≤ l) (x : ℕ) (hx : x ∈ S) (hxl : l ≤ d x) :
    ∃ y ∈ S, U y l ∧ l ≤ d y ∧ f y l = x := by
  have hiff := unfilled_iff S Lmax U d f hd hcount hmap hinj
  have hlL : l < Lmax := lt_of_le_of_lt hxl (hd x hx)
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := S.filter (fun y => l ≤ d y))
    (t := S.filter (fun y => l ≤ d y)) (fun y _ => f y l)
    (by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact hmap l hl y hy.1 ((hiff y hy.1 l hl hlL).2 hy.2))
    (by
      intro y y' hy hy' he
      rw [Finset.mem_filter] at hy hy'
      exact hinj l hl y hy.1 y' hy'.1 ((hiff y hy.1 l hl hlL).2 hy.2)
        ((hiff y' hy'.1 l hl hlL).2 hy'.2) he)
    le_rfl
  obtain ⟨y, hy, he⟩ := hsurj x (by rw [Finset.mem_filter]; exact ⟨hx, hxl⟩)
  rw [Finset.mem_filter] at hy
  exact ⟨y, hy.1, (hiff y hy.1 l hl hlL).2 hy.2, hy.2, he.symm⟩

end OeisA358338
