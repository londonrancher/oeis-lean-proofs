import OeisProofs.A358338_Envelope.Count

/-!
# The layers at stage `D = 5463` (record value `m = 10924`)

At level `1` the modulus is `4 D - 5 = 21847`, in which `2` has order `156`; at level `2` it is
`4 D - 7 = 21845 = (2 ^ 16 - 1) / 3`, in which `2` has order `16`.  The bad sites at level `1`
are those with `2 x - 1 ≡ ± g 2 ^ j` (`g ∈ {1, 3}`), at most `312` of them; at level `2` those
with `2 x - 1 ≡ ± 2 ^ j (2 b - 1)` for a level-`1` bad `b`, at most `312 * 16 = 4992`.
All higher levels are declared bad.
-/

namespace OeisA358338

open Classical

/-- Bad sites at level `1`. -/
def B1 (x : ℕ) : Prop :=
  ∃ j : ℕ, ∃ g : ℤ, (g = 1 ∨ g = 3) ∧
    ((2 * (x : ℤ) - 1 ≡ g * 2 ^ j [ZMOD 21847]) ∨ (2 * (x : ℤ) - 1 ≡ -(g * 2 ^ j) [ZMOD 21847]))

/-- Bad sites at level `2`. -/
def B2 (x : ℕ) : Prop :=
  ∃ j b : ℕ, 1 ≤ b ∧ b ≤ 10923 ∧ B1 b ∧
    ((2 * (x : ℤ) - 1 ≡ 2 ^ j * (2 * b - 1) [ZMOD 21845]) ∨
      (2 * (x : ℤ) - 1 ≡ -(2 ^ j * (2 * b - 1)) [ZMOD 21845]))

/-- The layer family at stage `5463`. -/
def BadI (l : ℤ) (x : ℕ) : Prop := if l ≤ 1 then B1 x else if l = 2 then B2 x else True

theorem B2_of_B1 (x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ 10923) (hb : B1 x) : B2 x :=
  ⟨0, x, h1, h2, hb, Or.inl (by rw [pow_zero, one_mul])⟩

theorem B1_one : B1 1 := ⟨0, 1, Or.inl rfl, Or.inl (by decide)⟩

theorem B1_5462 : B1 5462 := ⟨155, 1, Or.inl rfl, Or.inr (by unfold Int.ModEq; norm_num)⟩

theorem B1_5463 : B1 5463 := ⟨155, 3, Or.inr rfl, Or.inl (by unfold Int.ModEq; norm_num)⟩

theorem cong_aux {n a b c : ℤ} (h1 : a ≡ 2 * b [ZMOD n] ∨ a ≡ -(2 * b) [ZMOD n])
    (h2 : b ≡ c [ZMOD n] ∨ b ≡ -c [ZMOD n]) :
    a ≡ 2 * c [ZMOD n] ∨ a ≡ -(2 * c) [ZMOD n] := by
  simp only [Int.modEq_iff_dvd] at h1 h2 ⊢
  rcases h1 with ⟨k1, hk1⟩ | ⟨k1, hk1⟩ <;> rcases h2 with ⟨k2, hk2⟩ | ⟨k2, hk2⟩
  · exact Or.inl ⟨k1 + 2 * k2, by linear_combination hk1 + 2 * hk2⟩
  · exact Or.inr ⟨k1 + 2 * k2, by linear_combination hk1 + 2 * hk2⟩
  · exact Or.inr ⟨k1 - 2 * k2, by linear_combination hk1 - 2 * hk2⟩
  · exact Or.inl ⟨k1 - 2 * k2, by linear_combination hk1 - 2 * hk2⟩

theorem layersI : Layers 5463 BadI where
  root := by
    intro l x hl hx1 hx3 hc
    unfold BadI
    split_ifs with h1 h2
    · rcases hc with rfl | ⟨hxD, hle⟩
      · exact B1_one
      · have : x = 5462 ∨ x = 5463 := by omega
        rcases this with rfl | rfl
        · exact B1_5462
        · exact B1_5463
    · rcases hc with rfl | ⟨hxD, hle⟩
      · exact B2_of_B1 1 le_rfl (by norm_num) B1_one
      · have : x = 5462 ∨ x = 5463 := by omega
        rcases this with rfl | rfl
        · exact B2_of_B1 _ (by norm_num) (by norm_num) B1_5462
        · exact B2_of_B1 _ (by norm_num) (by norm_num) B1_5463
  mono := by
    intro l x hl hx1 hx3 hb
    unfold BadI at hb ⊢
    split_ifs at hb ⊢ <;> first | trivial | (exfalso; omega) | exact B2_of_B1 x hx1 (by omega) hb
  step := by
    intro l x y hl hb hcong
    unfold BadI at hb ⊢
    split_ifs at hb ⊢ with h1 h2
    · have hl1 : l = 1 := by omega
      subst hl1
      have hK : (4 * ((5463 : ℕ) : ℤ) - 3 - 2 * 1) = 21847 := by norm_num
      rw [hK] at hcong
      obtain ⟨j, g, hg, hx⟩ := hb
      refine ⟨j + 1, g, hg, ?_⟩
      have e : g * 2 ^ (j + 1) = 2 * (g * 2 ^ j) := by ring
      rw [e]
      exact cong_aux hcong hx
    · subst h2
      have hK : (4 * ((5463 : ℕ) : ℤ) - 3 - 2 * 2) = 21845 := by norm_num
      rw [hK] at hcong
      obtain ⟨j, b, hb1, hb2, hbb, hx⟩ := hb
      refine ⟨j + 1, b, hb1, hb2, hbb, ?_⟩
      have e : (2 : ℤ) ^ (j + 1) * (2 * b - 1) = 2 * (2 ^ j * (2 * b - 1)) := by ring
      rw [e]
      exact cong_aux hcong hx

/-! ## Counting the bad sites -/

/-- Decoding a residue `± c` into the site `x` with `2 x - 1 ≡ ± c`. -/
def decK (K P : ℕ) : ℕ := if P % K % 2 = 1 then (P % K + 1) / 2 else (K - P % K + 1) / 2

theorem decK_gen (K x P : ℕ) (hK : K % 2 = 1) (hx1 : 1 ≤ x) (hx : 2 * x < K)
    (h : (2 * (x : ℤ) - 1 ≡ P [ZMOD K]) ∨ (2 * (x : ℤ) - 1 ≡ -(P : ℤ) [ZMOD K])) :
    decK K P = x := by
  have hK0 : 0 < K := by omega
  have hP := Nat.mod_add_div P K
  have hc := Nat.mod_lt P hK0
  have hd : (K : ℤ) ∣ ↑P - (2 * ↑x - 1) ∨ (K : ℤ) ∣ -↑P - (2 * ↑x - 1) := by
    rcases h with h | h
    · exact Or.inl h.dvd
    · exact Or.inr h.dvd
  clear h
  unfold decK
  generalize P % K = c at hP hc ⊢
  generalize P / K = q at hP
  subst hP
  push_cast at hd
  rcases hd with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- `c = 2 x - 1`
    have e : (c : ℤ) - (2 * x - 1) = K * (k - q) := by linarith
    have hkq : k - q = 0 := by
      rcases lt_trichotomy (k - q) 0 with h | h | h
      · have : (K : ℤ) * (k - q) ≤ -K := by nlinarith
        omega
      · exact h
      · have : (K : ℤ) ≤ K * (k - q) := by nlinarith
        omega
    rw [hkq, mul_zero] at e
    have : c = 2 * x - 1 := by omega
    subst this
    split_ifs <;> omega
  · -- `c = K - (2 x - 1)`
    have e : (c : ℤ) + (2 * x - 1) = K * (-(k + q)) := by linarith
    have hkq : -(k + q) = 1 := by
      rcases lt_trichotomy (-(k + q)) 1 with h | h | h
      · have : (K : ℤ) * (-(k + q)) ≤ 0 := by nlinarith
        omega
      · exact h
      · have : (2 * K : ℤ) ≤ K * (-(k + q)) := by nlinarith
        omega
    rw [hkq, mul_one] at e
    have : c = K + 1 - 2 * x := by omega
    subst this
    split_ifs <;> omega
theorem pow_period (n p : ℕ) (hp : (2 : ℤ) ^ p ≡ 1 [ZMOD n]) (j : ℕ) :
    (2 : ℤ) ^ j ≡ 2 ^ (j % p) [ZMOD n] := by
  have e : (2 : ℤ) ^ j = 2 ^ (j % p) * (2 ^ p) ^ (j / p) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [e]
  calc (2 : ℤ) ^ (j % p) * (2 ^ p) ^ (j / p) ≡ 2 ^ (j % p) * 1 ^ (j / p) [ZMOD n] :=
        (hp.pow _).mul_left _
    _ = 2 ^ (j % p) := by rw [one_pow, mul_one]

theorem sign_trans {n a b c : ℤ} (h1 : a ≡ b [ZMOD n] ∨ a ≡ -b [ZMOD n]) (h2 : b ≡ c [ZMOD n]) :
    a ≡ c [ZMOD n] ∨ a ≡ -c [ZMOD n] := by
  rcases h1 with h | h
  · exact Or.inl (h.trans h2)
  · exact Or.inr (h.trans h2.neg)

theorem card_B1 (M : ℕ) (hM : M ≤ 10923) : ((Finset.Icc 1 M).filter B1).card ≤ 312 := by
  have hsub : (Finset.Icc 1 M).filter B1 ⊆
      (Finset.range 2 ×ˢ Finset.range 156).image
        (fun p : ℕ × ℕ => decK 21847 ((2 * p.1 + 1) * 2 ^ p.2)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hx1, hx2⟩, j, g, hg, hcong⟩ := hx
    rw [Finset.mem_image]
    have hper := pow_period 21847 156 (by decide) j
    have h' := sign_trans hcong (hper.mul_left g)
    rcases hg with rfl | rfl
    · refine ⟨(0, j % 156), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]; omega
      · apply decK_gen 21847 x _ (by norm_num) hx1 (by omega)
        push_cast
        simpa using h'
    · refine ⟨(1, j % 156), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]; omega
      · apply decK_gen 21847 x _ (by norm_num) hx1 (by omega)
        push_cast
        simpa using h'
  calc ((Finset.Icc 1 M).filter B1).card ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.range 2 ×ˢ Finset.range 156).card := Finset.card_image_le
    _ = 312 := by simp

theorem card_B2 : ((Finset.Icc 1 10922).filter B2).card ≤ 4992 := by
  have hsub : (Finset.Icc 1 10922).filter B2 ⊆
      ((Finset.Icc 1 10923).filter B1 ×ˢ Finset.range 16).image
        (fun p : ℕ × ℕ => decK 21845 (2 ^ p.2 * (2 * p.1 - 1))) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hx1, hx2⟩, j, b, hb1, hb2, hbb, hcong⟩ := hx
    rw [Finset.mem_image]
    have hper := pow_period 21845 16 (by decide) j
    have h' := sign_trans hcong (hper.mul_right (2 * (b : ℤ) - 1))
    refine ⟨(b, j % 16), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hb1, hb2⟩, hbb⟩, by omega⟩
    · apply decK_gen 21845 x _ (by norm_num) hx1 (by omega)
      have : ((2 * b - 1 : ℕ) : ℤ) = 2 * (b : ℤ) - 1 := by omega
      push_cast [this]
      exact h'
  calc ((Finset.Icc 1 10922).filter B2).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 10923).filter B1 ×ˢ Finset.range 16).card := Finset.card_image_le
    _ = ((Finset.Icc 1 10923).filter B1).card * 16 := by simp
    _ ≤ 312 * 16 := Nat.mul_le_mul_right _ (card_B1 10923 le_rfl)
    _ = 4992 := by norm_num

theorem notBad1_card :
    10611 ≤ ((Finset.Icc 1 (2 * 5463 - 3)).filter (fun x => ¬ BadI 1 x)).card := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (2 * 5463 - 3)) (BadI 1)
  have e : (Finset.Icc 1 (2 * 5463 - 3)).filter (BadI 1) = (Finset.Icc 1 10923).filter B1 := by
    ext x; simp [BadI]
  rw [e] at h
  have := card_B1 10923 le_rfl
  simp only [Nat.card_Icc] at h
  omega

theorem notBad2_card :
    5930 ≤ ((Finset.Icc 1 (2 * 5463 - 4)).filter (fun x => ¬ BadI 2 x)).card := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (2 * 5463 - 4)) (BadI 2)
  have e : (Finset.Icc 1 (2 * 5463 - 4)).filter (BadI 2) = (Finset.Icc 1 10922).filter B2 := by
    ext x; simp [BadI]
  rw [e] at h
  have := card_B2
  simp only [Nat.card_Icc] at h
  omega

theorem capsum : ∑ x ∈ Finset.range (2 * 5463 - 2), cap 5463 x = 59672352 := by
  decide +kernel

/-- The record `10924` is reached by a time `s < 59655812`. -/
theorem record_10924 : ∃ s, s < 59655812 ∧ pos (s + 1) = 10924 := by
  have := record_exists (D := 5463) (Bad := BadI) (by norm_num) layersI 59655812 (by
    have h1 := notBad1_card
    have h2 := notBad2_card
    rw [capsum]
    omega)
  simpa using this

end OeisA358338
