import OeisProofs.A401747.Caps

/-!
# Layers of used exits for A401747

In the budget coordinate `I = n - x` the exit with reverse index `i` of the site `x` lands
at `n - lvl n i I`, where `lvl n i I = 2 I - i` if `2 I ≤ n + i` and `2 n + 1 - 2 I + i`
otherwise.  `Bad n i` is the smallest family of sets that contains the root `I = n` at level
`0`, passes from level `i` to level `i + 1` on `[i + 2, n]`, and is closed under `lvl n i`.
`used_of_bad`: at the `n`-th return, if `I ∈ Bad n i` then the exit with reverse index `i`
of the site `n - I` has been used.
-/

namespace OeisA401747

theorem arr_eq_dep_of_pos_zero {T : ℕ} (hT : pos T = 0) (x : ℤ) : arr T x = dep T x := by
  have h1 := arr_add T x
  have h2 := dep_succ T x
  rw [hT] at h2
  by_cases hx : x = 0
  · subst hx
    simp at h1 h2
    omega
  · have hx' : ¬ (0 : ℤ) = x := fun h => hx h.symm
    simp [hx, hx'] at h1 h2
    omega

/-- Every departure number below `dep T y` was actually made at some earlier time. -/
theorem dep_step_exists (T : ℕ) (y : ℤ) (j : ℕ) (h : j < dep T y) :
    ∃ s, s < T ∧ pos s = y ∧ dep s y = j := by
  induction T with
  | zero => simp [dep_zero] at h
  | succ T ih =>
    have hs := dep_succ T y
    by_cases hj : j < dep T y
    · obtain ⟨s, h1, h2, h3⟩ := ih hj
      exact ⟨s, by omega, h2, h3⟩
    · by_cases hp : pos T = y
      · simp only [hp, ↓reduceIte] at hs
        exact ⟨T, by omega, hp, by omega⟩
      · simp only [hp, ↓reduceIte] at hs
        omega

/-- The site where the exit with reverse index `i` of `x` lands. -/
def land (n : ℕ) (x i : ℤ) : ℤ :=
  if (n : ℤ) - 2 * x ≤ i then 2 * x - n + i else (n : ℤ) - 2 * x - i - 1

/-- The site from which the exit with reverse index `i` lands on `x`. -/
def src (n : ℕ) (x i : ℤ) : ℤ :=
  if (x + n - i) % 2 = 0 then (x + n - i) / 2 else ((n : ℤ) - i - 1 - x) / 2

/-- A jump that lands on `x` with reverse index `i` starts at `src n x i`. -/
theorem pos_eq_src (n s : ℕ) : pos s = src n (pos (s + 1)) (ri n s) := by
  have e := pos_succ_ri n s
  unfold src
  split_ifs at e ⊢ <;> omega

theorem src_land (n : ℕ) (x i : ℤ) : src n (land n x i) i = x := by
  unfold src land
  split_ifs <;> omega

/-- If a jump made before time `T` lands on `x` with reverse index `i`, then the
corresponding exit of the source site was used. -/
theorem hit_used {n T s : ℕ} (hs : s < T) :
    cap n (src n (pos (s + 1)) (ri n s)) - ri n s ≤ dep T (src n (pos (s + 1)) (ri n s)) := by
  rw [← pos_eq_src]
  have h1 := dep_lt hs
  unfold ri
  omega

/-- Reverse indices on which some jump before time `T` lands on `x`. -/
def hitSet (n T : ℕ) (x : ℤ) : Finset ℕ :=
  ((Finset.range T).filter fun s => pos (s + 1) = x).image fun s => (ri n s).toNat

/-- Reverse indices below the cap on which no jump before time `T` lands on `x`. -/
def missSet (n T : ℕ) (x : ℤ) : Finset ℕ := Finset.range (cap n x).toNat \ hitSet n T x

/-- At the `n`-th return the number of missing indices at `x` is the deficit of `x`. -/
theorem card_missSet {n T : ℕ} (hT : pos T = 0) (hd : dep T 0 = n) (x : ℤ) :
    ((missSet n T x).card : ℤ) = max (cap n x) 0 - dep T x := by
  have hW : Within n T := within_of_dep_zero n T (by omega)
  have hsub : hitSet n T x ⊆ Finset.range (cap n x).toNat := by
    intro k hk
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
    exact ri_toNat_mapsTo n T x hW s hs
  have hcard : (hitSet n T x).card = arr T x :=
    Finset.card_image_of_injOn (ri_toNat_injOn n T x hW)
  have hle := Finset.card_le_card hsub
  unfold missSet
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_range] at *
  rw [hcard, arr_eq_dep_of_pos_zero hT] at *
  omega

/-- `Used n T i x`: the site `x ≥ 0` has an exit with reverse index `i`, and that exit was
used among the first `T` jumps. -/
def Used (n T i : ℕ) (x : ℤ) : Prop := 0 ≤ x ∧ (i : ℤ) < cap n x ∧ cap n x - i ≤ dep T x

theorem src_site {n : ℕ} (x : ℤ) (i : ℕ) (h0 : 0 ≤ x) (hi : (i : ℤ) < cap n x) :
    0 ≤ src n x i ∧ (i : ℤ) < cap n (src n x i) := by
  unfold src cap at *
  split_ifs <;> omega

theorem land_site {n : ℕ} (x : ℤ) (i : ℕ) (h0 : 0 ≤ x) (hi : (i : ℤ) < cap n x) :
    0 ≤ land n x i ∧ (i : ℤ) < cap n (land n x i) := by
  unfold land cap at *
  split_ifs <;> omega

theorem src_inj {n : ℕ} (x x' : ℤ) (i : ℕ) (h0 : 0 ≤ x) (h0' : 0 ≤ x')
    (h : src n x i = src n x' i) : x = x' := by
  unfold src at *
  split_ifs at h <;> omega

/-- If the set of sites whose exit `j` was used is closed under `src · j`, it is also closed
in the forward direction (an injective self-map of a finite set is onto). -/
theorem used_forward {n T : ℕ} (j : ℕ)
    (hA : ∀ x, Used n T j x → Used n T j (src n x j))
    (x : ℤ) (hx0 : 0 ≤ x) (hu : Used n T j (src n x j)) :
    Used n T j x := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, ∀ z, z ∈ S ↔ ((0 ≤ z ∧ z ≤ n) ∧ Used n T j z) :=
    ⟨(Finset.Icc (0 : ℤ) (n : ℤ)).filter (fun z => Used n T j z), fun z => by
      rw [Finset.mem_filter, Finset.mem_Icc]⟩
  have hrange : ∀ z, Used n T j z → (0 ≤ z ∧ z ≤ n) := by
    intro z hz
    obtain ⟨h1, h2, -⟩ := hz
    unfold cap at h2
    omega
  have hmaps : ∀ z ∈ S, src n z j ∈ S := by
    intro z hz
    rw [hS] at hz ⊢
    have h1 := hA z hz.2
    exact ⟨hrange _ h1, h1⟩
  have hinj : Set.InjOn (fun z => src n z j) (S : Set ℤ) := by
    intro z hz z' hz' he
    have h1 := ((hS z).1 hz).2
    have h2 := ((hS z').1 hz').2
    exact src_inj z z' j h1.1 h2.1 he
  have himg : S.image (fun z => src n z j) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact hmaps z hz
    · rw [Finset.card_image_of_injOn hinj]
  have hmem : src n x j ∈ S.image (fun z => src n z j) := by
    rw [himg, hS]
    exact ⟨hrange _ hu, hu⟩
  obtain ⟨z, hz, he⟩ := Finset.mem_image.1 hmem
  have hz' := ((hS z).1 hz).2
  have hzx : z = x := src_inj z x j hz'.1 hx0 he
  rw [← hzx]
  exact hz'

/-- Backward closure: if exit `i` of `x` was used by the `n`-th return, then the jump with
reverse index `i` landing on `x` was made, so exit `i` of its source was used. -/
theorem used_src {n T : ℕ} (hT : pos T = 0) (hd : dep T 0 = n) (i : ℕ) :
    ∀ x, Used n T i x → Used n T i (src n x i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro x hx
    obtain ⟨hx0, hi, hu⟩ := hx
    have hW : Within n T := within_of_dep_zero n T (by omega)
    have hcap := dep_le_cap n T x (by omega)
    have hcm := card_missSet hT hd x
    have hsub : Finset.range (cap n x - dep T x).toNat ⊆ missSet n T x := by
      intro j hj
      rw [Finset.mem_range] at hj
      by_contra hcon
      have hjh : j ∈ hitSet n T x := by
        unfold missSet at hcon
        rw [Finset.mem_sdiff, Finset.mem_range] at hcon
        by_contra h'
        exact hcon ⟨by omega, h'⟩
      unfold hitSet at hjh
      obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 hjh
      rw [Finset.mem_filter, Finset.mem_range] at hs
      have hse' : (ri n s).toNat = j := hse
      have h0 := hW s hs.1
      have hrj : ri n s = (j : ℤ) := by omega
      have hused := hit_used (n := n) hs.1
      rw [hs.2, hrj] at hused
      have hjlt : j < i := by omega
      have hcs := src_site (n := n) x j hx0 (by omega)
      have hfw := used_forward j (ih j hjlt) x hx0 ⟨hcs.1, hcs.2, hused⟩
      have := hfw.2.2
      omega
    have heq : Finset.range (cap n x - dep T x).toNat = missSet n T x := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_range]
      omega
    have hih : i ∈ hitSet n T x := by
      by_contra h'
      have hm : i ∈ missSet n T x := by
        unfold missSet
        rw [Finset.mem_sdiff, Finset.mem_range]
        exact ⟨by omega, h'⟩
      rw [← heq, Finset.mem_range] at hm
      omega
    unfold hitSet at hih
    obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 hih
    rw [Finset.mem_filter, Finset.mem_range] at hs
    have hse' : (ri n s).toNat = i := hse
    have h0 := hW s hs.1
    have hri : ri n s = (i : ℤ) := by omega
    have hused := hit_used (n := n) hs.1
    rw [hs.2, hri] at hused
    have hcs := src_site (n := n) x i hx0 hi
    exact ⟨hcs.1, hcs.2, hused⟩

/-- Forward closure: if exit `i` of `x` was used, so was exit `i` of the site it lands on. -/
theorem used_land {n T : ℕ} (hT : pos T = 0) (hd : dep T 0 = n) (i : ℕ) (x : ℤ)
    (hu : Used n T i x) : Used n T i (land n x i) := by
  have hs := land_site (n := n) x i hu.1 hu.2.1
  apply used_forward i (used_src hT hd i) _ hs.1
  rw [src_land]
  exact hu

/-! ## The layers -/

/-- The level-`i` map in the budget coordinate `I = n - x`. -/
def lvl (n i : ℕ) (I : ℤ) : ℤ :=
  if 2 * I ≤ (n : ℤ) + i then 2 * I - i else 2 * (n : ℤ) + 1 - 2 * I + i

theorem lvl_eq_land (n i : ℕ) (I : ℤ) : (n : ℤ) - lvl n i I = land n ((n : ℤ) - I) i := by
  unfold lvl land
  split_ifs <;> omega

/-- `Bad n i I`: the layer description of the used exits. -/
inductive Bad (n : ℕ) : ℕ → ℤ → Prop
  | root : Bad n 0 n
  | up {i : ℕ} {I : ℤ} : Bad n i I → (i : ℤ) + 2 ≤ I → I ≤ n → Bad n (i + 1) I
  | step {i : ℕ} {I : ℤ} : Bad n i I → Bad n i (lvl n i I)

theorem lvl_range (n i : ℕ) (I : ℤ) (h1 : (i : ℤ) + 1 ≤ I) (h2 : I ≤ n) :
    (i : ℤ) + 1 ≤ lvl n i I ∧ lvl n i I ≤ n := by
  unfold lvl
  split_ifs <;> omega

theorem lvl_inj (n i : ℕ) (I I' : ℤ) (h : lvl n i I = lvl n i I') : I = I' := by
  unfold lvl at h
  split_ifs at h <;> omega

theorem bad_range {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {I : ℤ} (h : Bad n i I) :
    (i : ℤ) + 1 ≤ I ∧ I ≤ n := by
  induction h with
  | root => push_cast; omega
  | up _ h1 h2 _ => push_cast; omega
  | step _ ih => exact lvl_range n _ _ ih.1 ih.2

/-- **Bad ⇒ used.** At the `n`-th return, if `I` is bad at level `i` then the exit with reverse
index `i` of the site `n - I` has been used. -/
theorem used_of_bad {n T : ℕ} (hn : 1 ≤ n) (hT : pos T = 0) (hd : dep T 0 = n) {i : ℕ}
    {I : ℤ} (h : Bad n i I) : Used n T i ((n : ℤ) - I) := by
  induction h with
  | root =>
    refine ⟨by omega, ?_, ?_⟩
    · unfold cap; push_cast; omega
    · unfold cap; rw [sub_self, hd]; push_cast; omega
  | up _ h1 h2 ih =>
    obtain ⟨u1, u2, u3⟩ := ih
    refine ⟨u1, ?_, ?_⟩
    · unfold cap at *; push_cast; omega
    · push_cast; omega
  | @step i I _ ih =>
    rw [lvl_eq_land]
    exact used_land hT hd i _ ih

end OeisA401747
