import OeisProofs.A358338_Envelope.Defs

/-!
# The layer structure of A358338 before a record

Fix `D ≥ 3` and put `N = 2 D - 1`, `m = N - 1 = 2 D - 2`.  The `k`-th departure from `x`
gets the *level* `lvl D x k = N - x - k` if it is a down move (`1 ≤ x`, `k ≤ x`), and
`N + 1 - x - k` otherwise (an up move).  With `u = 2 x - 1`, a departure at level `l` from `x`
lands on `y` with `2 y - 1 ≡ ± 2 (2 x - 1) (mod 4 D - 3 - 2 l)`.

As long as site `1` has not made its `N`-th departure (the one that reaches the record
value `m`), every departure is *good*: either it leaves `0` (at most `D` times), or it is the
single level-`0` departure of the site `D` (its `(D-1)`-th, which lands on `1`), or it has
level `≥ 1` and its site is in `Bad l` for any family `Bad` of "layers" closed under the
congruence moves, monotone in the level, and containing a few explicit roots.  Counting the
slots then bounds the time of the record.
-/

namespace OeisA358338

/-- Level of the `k`-th departure from `x` at stage `D`. -/
def lvl (D x k : ℕ) : ℤ :=
  if 1 ≤ x ∧ k ≤ x then 2 * (D : ℤ) - 1 - x - k else 2 * (D : ℤ) - x - k

/-- Level of the jump made at time `s`. -/
def lev (D s : ℕ) : ℤ := lvl D (pos s) (dep s (pos s) + 1)

theorem step_facts (D s : ℕ) :
    (1 ≤ pos s ∧ dep s (pos s) + 1 ≤ pos s ∧ pos (s + 1) + (dep s (pos s) + 1) = pos s ∧
      lev D s = 2 * (D : ℤ) - 1 - pos s - (dep s (pos s) + 1)) ∨
    (pos s < dep s (pos s) + 1 ∧ pos (s + 1) + pos s = dep s (pos s) + 1 ∧
      lev D s = 2 * (D : ℤ) - pos s - (dep s (pos s) + 1)) := by
  have e := pos_succ s
  unfold lev lvl
  by_cases h : 1 ≤ pos s ∧ dep s (pos s) + 1 ≤ pos s
  · left
    rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    refine ⟨h.1, h.2, by omega, by push_cast; ring⟩
  · right
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    refine ⟨by omega, by omega, by push_cast; ring⟩

/-- A landing site and a level determine the jump. -/
theorem lev_inj (D s s' : ℕ) (h1 : pos (s + 1) = pos (s' + 1)) (h2 : lev D s = lev D s') :
    s = s' := by
  have hp : pos s = pos s' ∧ dep s (pos s) = dep s' (pos s') := by
    rcases step_facts D s with h | h <;> rcases step_facts D s' with h' | h' <;> omega
  obtain ⟨hp, hd⟩ := hp
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · have := dep_lt hlt
    rw [hp] at this hd
    omega
  · exact heq
  · have := dep_lt hgt
    rw [← hp] at this hd
    omega

/-- Arrival counting: if all jumps landing on `x` before `s` have levels in `S`,
there are at most `|S|` of them. -/
theorem arr_le_card (D s x : ℕ) (S : Finset ℤ)
    (h : ∀ s', s' < s → pos (s' + 1) = x → lev D s' ∈ S) : arr s x ≤ S.card := by
  unfold arr
  apply Finset.card_le_card_of_injOn (lev D)
  · intro s' hs'
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs'
    exact h s' hs'.1 hs'.2
  · intro s' hs' s'' hs'' he
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs' hs''
    exact lev_inj D s' s'' (by rw [hs'.2, hs''.2]) he

/-- The axioms of a family of layers at stage `D`. -/
structure Layers (D : ℕ) (Bad : ℤ → ℕ → Prop) : Prop where
  root : ∀ (l : ℤ) (x : ℕ), 1 ≤ l → 1 ≤ x → x + 3 ≤ 2 * D →
    (x = 1 ∨ (x ≤ D ∧ 2 * (D : ℤ) - 1 ≤ l + 2 * x)) → Bad l x
  mono : ∀ (l : ℤ) (x : ℕ), 1 ≤ l → 1 ≤ x → x + 3 ≤ 2 * D → Bad l x → Bad (l + 1) x
  step : ∀ (l : ℤ) (x y : ℕ), 1 ≤ l → Bad l x →
    ((2 * (y : ℤ) - 1) ≡ 2 * (2 * x - 1) [ZMOD (4 * D - 3 - 2 * l)] ∨
      (2 * (y : ℤ) - 1) ≡ -(2 * (2 * x - 1)) [ZMOD (4 * D - 3 - 2 * l)]) → Bad l y

theorem Layers.le {D : ℕ} {Bad : ℤ → ℕ → Prop} (hL : Layers D Bad) (x : ℕ) (hx1 : 1 ≤ x)
    (hx : x + 3 ≤ 2 * D) (l : ℤ) (hl : 1 ≤ l) (h : Bad l x) :
    ∀ n : ℕ, Bad (l + n) x := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := hL.mono (l + n) x (by omega) hx1 hx ih
    push_cast
    rwa [← add_assoc]

theorem Layers.le' {D : ℕ} {Bad : ℤ → ℕ → Prop} (hL : Layers D Bad) (x : ℕ) (hx1 : 1 ≤ x)
    (hx : x + 3 ≤ 2 * D) (l l' : ℤ) (hl : 1 ≤ l) (hll : l ≤ l') (h : Bad l x) : Bad l' x := by
  have := hL.le x hx1 hx l hl h (l' - l).toNat
  rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this

/-- A departure is *good*. -/
def Good (D : ℕ) (Bad : ℤ → ℕ → Prop) (s : ℕ) : Prop :=
  (pos s = 0 ∧ dep s 0 + 1 ≤ D) ∨ (pos s = D ∧ dep s D + 2 = D) ∨
    (1 ≤ pos s ∧ 1 ≤ lev D s ∧ Bad (lev D s) (pos s))

/-- Site `1` has not yet made its `(2 D - 1)`-th departure. -/
def NoRec (D t : ℕ) : Prop := ∀ s, s < t → ¬ (pos s = 1 ∧ dep s 1 + 2 = 2 * D)

/-- What a good jump looks like from its landing site. -/
theorem arrival_cases {D : ℕ} {Bad : ℤ → ℕ → Prop} (hD : 3 ≤ D) (s : ℕ) (hg : Good D Bad s) :
    pos (s + 1) + 3 ≤ 2 * D ∧
    ((pos s = 0 ∧ lev D s = 2 * (D : ℤ) - pos (s + 1) ∧ pos (s + 1) ≤ D ∧ 1 ≤ pos (s + 1)) ∨
     (pos (s + 1) = 1 ∧ lev D s = 0) ∨
     (1 ≤ pos s ∧ 1 ≤ lev D s ∧ lev D s + 2 + pos (s + 1) ≤ 2 * (D : ℤ) ∧
       Bad (lev D s) (pos s) ∧
       ((2 * (pos (s + 1) : ℤ) - 1) ≡ 2 * (2 * pos s - 1) [ZMOD (4 * D - 3 - 2 * lev D s)] ∨
        (2 * (pos (s + 1) : ℤ) - 1) ≡ -(2 * (2 * pos s - 1))
          [ZMOD (4 * D - 3 - 2 * lev D s)]))) := by
  have hf := step_facts D s
  rcases hg with ⟨h0, hd⟩ | ⟨h0, hd⟩ | ⟨h1, hl, hb⟩
  · rw [h0] at hf
    rcases hf with hf | hf
    · omega
    · refine ⟨by omega, Or.inl ⟨h0, ?_, by omega, by omega⟩⟩
      rw [hf.2.2]
      push_cast
      omega
  · rw [h0] at hf
    rcases hf with hf | hf
    · refine ⟨by omega, Or.inr (Or.inl ⟨by omega, ?_⟩)⟩
      rw [hf.2.2.2]
      omega
    · omega
  · rcases hf with hf | hf
    · refine ⟨by omega, Or.inr (Or.inr ⟨h1, hl, by omega, hb, Or.inl ?_⟩)⟩
      rw [Int.modEq_iff_dvd]
      exact ⟨1, by rw [hf.2.2.2]; omega⟩
    · refine ⟨by omega, Or.inr (Or.inr ⟨h1, hl, by omega, hb, Or.inr ?_⟩)⟩
      rw [Int.modEq_iff_dvd]
      exact ⟨-1, by rw [hf.2.2]; omega⟩

/-- **Main invariant.** Before site `1` makes its `(2 D - 1)`-th departure, every departure
is good. -/
theorem good_of_noRec {D : ℕ} {Bad : ℤ → ℕ → Prop} (hD : 3 ≤ D) (hL : Layers D Bad) (t : ℕ)
    (ht : NoRec D t) : ∀ s, s < t → Good D Bad s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    have IH : ∀ s', s' < s → Good D Bad s' := fun s' h => ih s' h (by omega)
    have hAC : ∀ s', s' < s → _ := fun s' h => arrival_cases (Bad := Bad) hD s' (IH s' h)
    have harr := arr_add s (pos s)
    have hds := dep_succ s (pos s)
    simp only [↓reduceIte] at hds
    have hf := step_facts D s
    by_cases hx0 : pos s = 0
    · -- departures from `0`
      left
      refine ⟨hx0, ?_⟩
      rw [hx0] at harr hds
      simp only [↓reduceIte] at harr
      have hS : ∀ s', s' < s → pos (s' + 1) = 0 → lev D s' ∈
          (Finset.Icc 1 (D - 1)).image (fun z : ℕ => 2 * (D : ℤ) - 1 - 2 * z) := by
        intro s' hs' hy
        obtain ⟨-, hc⟩ := hAC s' hs'
        rw [Finset.mem_image]
        rcases hc with ⟨-, -, -, h⟩ | ⟨h, -⟩ | ⟨h1, h2, -, -, -⟩
        · omega
        · omega
        · refine ⟨pos s', ?_, ?_⟩
          · rcases step_facts D s' with hf' | hf'
            · rw [Finset.mem_Icc]; omega
            · omega
          · rcases step_facts D s' with hf' | hf'
            · rw [hf'.2.2.2]; omega
            · omega
      have h1 := arr_le_card D s 0 _ hS
      have h2 := Finset.card_image_le (s := Finset.Icc 1 (D - 1))
        (f := fun z : ℕ => 2 * (D : ℤ) - 1 - 2 * z)
      rw [Nat.card_Icc] at h2
      omega
    · -- departures from `x ≥ 1`
      have hx1 : 1 ≤ pos s := by omega
      simp only [hx0, ↓reduceIte, add_zero] at harr
      -- position bound
      have hxb : pos s + 3 ≤ 2 * D := by
        rcases Nat.eq_zero_or_pos s with h | h
        · subst h; exact absurd pos_zero hx0
        · obtain ⟨s'', rfl⟩ : ∃ s'', s = s'' + 1 := ⟨s - 1, by omega⟩
          exact (hAC s'' (by omega)).1
      -- the level of this departure is at most `2 D - 2 - x`
      have hlx : lev D s + 2 + pos s ≤ 2 * (D : ℤ) := by
        rcases hf with hf | hf <;> omega
      by_cases hA : ∃ s', s' < s ∧ pos (s' + 1) = pos s ∧ lev D s' ≤ lev D s
      · obtain ⟨s', hs', hy, hle⟩ := hA
        obtain ⟨-, hc⟩ := hAC s' hs'
        rw [hy] at hc
        rcases hc with ⟨-, h, -, -⟩ | ⟨h1, h0⟩ | ⟨-, h2, -, hb, hcong⟩
        · omega
        · -- the site `1`, after the level-`0` arrival
          right; right
          have hS : ∀ s'', s'' < s → pos (s'' + 1) = 1 → lev D s'' ∈
              insert (2 * (D : ℤ) - 1) (Finset.Icc 0 (2 * (D : ℤ) - 3)) := by
            intro s'' hs'' hy''
            obtain ⟨-, hc⟩ := hAC s'' hs''
            rw [hy''] at hc
            rw [Finset.mem_insert, Finset.mem_Icc]
            push_cast at hc
            omega
          have hc1 := arr_le_card D s 1 _ hS
          have hc2 := Finset.card_insert_le (2 * (D : ℤ) - 1) (Finset.Icc 0 (2 * (D : ℤ) - 3))
          rw [Int.card_Icc] at hc2
          have hnr := ht s hs
          rw [h1] at harr hnr
          have hlev : 1 ≤ lev D s := by
            rcases hf with hf | hf
            · rw [h1] at hf; omega
            · rw [h1] at hf; omega
          refine ⟨hx1, hlev, hL.root _ _ hlev hx1 hxb (Or.inl h1)⟩
        · right; right
          have hl1 : 1 ≤ lev D s := le_trans h2 hle
          refine ⟨hx1, hl1, ?_⟩
          have hb' := hL.step _ _ _ h2 hb hcong
          exact hL.le' (pos s) hx1 hxb _ _ h2 hle hb'
      · push Not at hA
        have hS : ∀ s', s' < s → pos (s' + 1) = pos s → lev D s' ∈
            insert (2 * (D : ℤ) - pos s) (Finset.Icc (lev D s + 1) (2 * (D : ℤ) - 2 - pos s)) := by
          intro s' hs' hy
          have h := hA s' hs' hy
          obtain ⟨-, hc⟩ := hAC s' hs'
          rw [hy] at hc
          rw [Finset.mem_insert, Finset.mem_Icc]
          omega
        have hc1 := arr_le_card D s (pos s) _ hS
        have hc2 := Finset.card_insert_le (2 * (D : ℤ) - pos s)
          (Finset.Icc (lev D s + 1) (2 * (D : ℤ) - 2 - pos s))
        rw [Int.card_Icc] at hc2
        rcases hf with hf | hf
        · -- a down move: an arrival from `0` must have happened
          by_cases h0 : ∃ s', s' < s ∧ pos (s' + 1) = pos s ∧ pos s' = 0
          · obtain ⟨s', hs', hy, hp0⟩ := h0
            obtain ⟨-, hc⟩ := hAC s' hs'
            rw [hy] at hc
            have hxD : pos s ≤ D := by
              rcases hc with ⟨-, -, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
            by_cases hl1 : 1 ≤ lev D s
            · right; right
              refine ⟨hx1, hl1, hL.root _ _ hl1 hx1 hxb (Or.inr ⟨hxD, by omega⟩)⟩
            · by_cases hk : dep s (pos s) + 2 = D
              · right; left
                refine ⟨by omega, ?_⟩
                have hxD' : pos s = D := by omega
                rw [hxD'] at hk; exact hk
              · exfalso
                -- the site `D` at its `D`-th departure: level `-1`
                have hxD' : pos s = D := by omega
                have hS' : ∀ s'', s'' < s → pos (s'' + 1) = pos s → lev D s'' ∈
                    insert (D : ℤ) (Finset.Icc 1 ((D : ℤ) - 2)) := by
                  intro s'' hs'' hy''
                  have h := hA s'' hs'' hy''
                  obtain ⟨-, hc⟩ := hAC s'' hs''
                  rw [hy''] at hc
                  rw [Finset.mem_insert, Finset.mem_Icc]
                  omega
                have hc3 := arr_le_card D s (pos s) _ hS'
                have hc4 := Finset.card_insert_le (D : ℤ) (Finset.Icc 1 ((D : ℤ) - 2))
                rw [Int.card_Icc] at hc4
                omega
          · exfalso
            push Not at h0
            have hS' : ∀ s', s' < s → pos (s' + 1) = pos s → lev D s' ∈
                Finset.Icc (lev D s + 1) (2 * (D : ℤ) - 2 - pos s) := by
              intro s' hs' hy
              have h := hA s' hs' hy
              have hnz := h0 s' hs' hy
              obtain ⟨-, hc⟩ := hAC s' hs'
              rw [hy] at hc
              rw [Finset.mem_Icc]
              omega
            have hc3 := arr_le_card D s (pos s) _ hS'
            rw [Int.card_Icc] at hc3
            omega
        · exfalso
          omega

end OeisA358338
