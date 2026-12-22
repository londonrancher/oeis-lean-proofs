import OeisProofs.A399658.Level1

/-!
# Level 1 as a coset-hitting problem, and the two-sided formula for `a n`

Write `N = 2n + 1`, `M = 2n - 1`.

* `conj_of_coset_hits`: suppose that for every divisor `d ≤ G` of `M` and every `c` coprime to
  `M / d` there is `t` with `1 ≤ d t ≤ 2n - 2`, `d t + 1` a power of `2` mod `N`, and `t` in the
  coset `c ⟨2⟩` mod `M / d`. If also `#{d ∣ M : d > G} · ⌊(2n-2)/(G+1)⌋ · log₂ n ≤ 4 n`, then
  `a n ≥ n² - 5 n`. This is the form in which character-sum estimates enter: the number of
  such `t` is a sum over one full period mod `M / d`, of a function of `t` mod `N · M / d`.
* `a_le_bad0`, `a_ge_bad0_sub`: `n² - n + #badSet n 0 - #goodSet n 1 · log₂ n ≤ a n ≤
  n² - n + #badSet n 0`.

The conjecture is Alper Ferudun's; these statements and their formalization are Michael
Archuleta's.
-/

namespace OeisA399658

/-- **Coset-hitting criterion for the bound at `n`.** -/
theorem conj_of_coset_hits (n T G : ℕ) (hn : 1 ≤ n) (h : a n = some T)
    (hhit : ∀ d c : ℕ, d ∣ 2 * n - 1 → d ≤ G → Nat.Coprime c ((2 * n - 1) / d) →
      ∃ t i k : ℕ, 1 ≤ t ∧ d * t ≤ 2 * n - 2 ∧
        (((d * t : ℕ) : ℤ) + 1 ≡ 2 ^ k [ZMOD (2 * (n : ℤ) + 1)]) ∧
        t ≡ 2 ^ i * c [MOD (2 * n - 1) / d])
    (hsmall : ((Nat.divisors (2 * n - 1)).filter fun d => G < d).card * ((2 * n - 2) / (G + 1))
      * Nat.log 2 n ≤ 4 * n) :
    n ^ 2 ≤ T + 5 * n := by
  refine conj_of_cover n T G hn h ?_ hsmall
  intro r hr1 hr2 hg
  set M := 2 * n - 1 with hM
  have hMpos : 0 < M := by omega
  set d := Nat.gcd r M with hd
  have hdM : d ∣ M := Nat.gcd_dvd_right r M
  have hdr : d ∣ r := Nat.gcd_dvd_left r M
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right r hMpos
  obtain ⟨t, i, k, ht1, ht2, hk, hti⟩ := hhit d (r / d) hdM hg
    (Nat.coprime_div_gcd_div_gcd hdpos)
  have hmul : d * t ≡ d * (2 ^ i * (r / d)) [MOD d * (M / d)] := Nat.ModEq.mul_left' d hti
  rw [Nat.mul_div_cancel' hdM] at hmul
  have hrd : d * (2 ^ i * (r / d)) = 2 ^ i * r := by
    rw [mul_left_comm, Nat.mul_div_cancel' hdr]
  rw [hrd] at hmul
  -- invert the power of two with Euler's theorem
  have hodd : Nat.Coprime 2 M := by
    rw [Nat.coprime_two_left]
    exact ⟨n - 1, by omega⟩
  have hφ : 0 < Nat.totient M := Nat.totient_pos.2 hMpos
  have he : (2 : ℕ) ^ (i * Nat.totient M) ≡ 1 [MOD M] := by
    rw [mul_comm, pow_mul]
    simpa using (Nat.ModEq.pow_totient hodd).pow i
  have hfin : r ≡ 2 ^ (i * (Nat.totient M - 1)) * (d * t) [MOD M] := by
    have h1 : 2 ^ (i * (Nat.totient M - 1)) * (d * t) ≡
        2 ^ (i * (Nat.totient M - 1)) * (2 ^ i * r) [MOD M] := Nat.ModEq.mul_left _ hmul
    have h2 : 2 ^ (i * (Nat.totient M - 1)) * (2 ^ i * r) = 2 ^ (i * Nat.totient M) * r := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      have : i * (Nat.totient M - 1) + i = i * (Nat.totient M - 1 + 1) := by ring
      rw [this, Nat.sub_add_cancel hφ]
    rw [h2] at h1
    have h3 : 2 ^ (i * Nat.totient M) * r ≡ 1 * r [MOD M] := Nat.ModEq.mul_right _ he
    rw [one_mul] at h3
    exact (h1.trans h3).symm
  refine ⟨d * t, i * (Nat.totient M - 1), k, ?_, ht2, hk, ?_⟩
  · exact Nat.mul_pos hdpos ht1
  · have hz := (Int.natCast_modEq_iff.2 hfin)
    have hMz : ((M : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by rw [hM]; push_cast [Nat.cast_sub (show 1 ≤ 2 * n by omega)]; ring
    rw [hMz] at hz
    push_cast at hz ⊢
    exact hz

/-- Upper bound: `a n ≤ n² - n + #badSet n 0`. -/
theorem a_le_bad0 (n T : ℕ) (hn : 1 ≤ n) (h : a n = some T) :
    T + n ≤ n ^ 2 + (badSet n 0).card := by
  have hd := deficit_eq n T h
  rw [← Finset.sum_range_add_sum_Ico _ hn] at hd
  simp only [Finset.sum_range_one] at hd
  have g0 := good_add_bad n 0 (Nat.zero_le n)
  have e : n ^ 2 = n * n := sq n
  have h4 : n * (n + 1) = n * n + n := by ring
  have := Nat.zero_le (∑ i ∈ Finset.Ico 1 n, (goodSet n i).card)
  omega

/-- Lower bound: `a n ≥ n² - n + #badSet n 0 - #goodSet n 1 · log₂ n`. -/
theorem a_ge_bad0_sub (n T : ℕ) (h : a n = some T) :
    n ^ 2 + (badSet n 0).card ≤ T + n + (goodSet n 1).card * Nat.log 2 n := by
  have hd := deficit_level1 n T h
  have g0 := good_add_bad n 0 (Nat.zero_le n)
  have e : n ^ 2 = n * n := sq n
  have h4 : n * (n + 1) = n * n + n := by ring
  omega

/-- Powers of two only depend on the exponent modulo a period. -/
theorem two_pow_mod_period (m : ℤ) (L k : ℕ) (hL : (2 : ℤ) ^ L ≡ 1 [ZMOD m]) :
    (2 : ℤ) ^ k ≡ 2 ^ (k % L) [ZMOD m] := by
  conv_lhs => rw [← Nat.div_add_mod k L, pow_add, pow_mul]
  simpa using (hL.pow (k / L)).mul_right (2 ^ (k % L))

/-- **Counting bound at level 1.** If `2 ^ LN ≡ 1 (mod 2n + 1)` and `2 ^ LM ≡ 1 (mod 2n - 1)` with `LN, LM > 0`,
at most `LN * LM` coordinates are bad at level 1. -/
theorem bad1_card_le (n LN LM : ℕ) (hLN : 0 < LN) (hLM : 0 < LM)
    (hN : (2 : ℤ) ^ LN ≡ 1 [ZMOD (2 * (n : ℤ) + 1)])
    (hM : (2 : ℤ) ^ LM ≡ 1 [ZMOD (2 * (n : ℤ) - 1)]) :
    (badSet n 1).card ≤ LN * LM := by
  classical
  let g : ℕ × ℕ → ℤ := fun p =>
    (2 ^ p.2 * ((2 : ℤ) ^ p.1 % (2 * (n : ℤ) + 1) - 1)) % (2 * (n : ℤ) - 1) + 1
  have hsub : badSet n 1 ⊆ (Finset.range LN ×ˢ Finset.range LM).image g := by
    intro R hR
    rw [mem_badSet] at hR
    obtain ⟨⟨h1, h2⟩, hb⟩ := hR
    push_cast at h1 h2
    rw [bad_succ_iff] at hb
    obtain ⟨j, b, hb1, hb2, hb0, hj⟩ := hb
    rw [bad_zero_iff] at hb0
    obtain ⟨k, hk⟩ := hb0
    push_cast at hb1 hb2 hj
    rw [show (2 * (n : ℤ) + 1 - 2) = 2 * (n : ℤ) - 1 by ring] at hj
    have hk' := hk.trans (two_pow_mod_period _ LN k hN)
    have hbe : b = (2 : ℤ) ^ (k % LN) % (2 * (n : ℤ) + 1) := by
      have := hk'
      unfold Int.ModEq at this
      rw [← this]
      exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
    have hj' : R - 1 ≡ 2 ^ (j % LM) * (b - 1) [ZMOD (2 * (n : ℤ) - 1)] :=
      hj.trans ((two_pow_mod_period _ LM j hM).mul_right _)
    have hRe : R - 1 = (2 ^ (j % LM) * (b - 1)) % (2 * (n : ℤ) - 1) := by
      unfold Int.ModEq at hj'
      rw [← hj']
      exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
    rw [Finset.mem_image]
    refine ⟨(k % LN, j % LM), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.mod_lt _ hLN, Nat.mod_lt _ hLM⟩
    · show (2 ^ (j % LM) * ((2 : ℤ) ^ (k % LN) % (2 * (n : ℤ) + 1) - 1)) % (2 * (n : ℤ) - 1) + 1 = R
      rw [← hbe, ← hRe]; ring
  calc (badSet n 1).card ≤ ((Finset.range LN ×ˢ Finset.range LM).image g).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range LN ×ˢ Finset.range LM).card := Finset.card_image_le
    _ = LN * LM := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- **Converse to the level-1 test.** All but `LN * LM` of the `2n - 2` coordinates are good at
level 1. So the level-1 test `#goodSet n 1 · log₂ n ≤ 4 n` can only pass when the product of the
orders of `2` modulo `2n + 1` and `2n - 1` is about `2n` or more. -/
theorem good1_card_ge (n LN LM : ℕ) (hn : 1 ≤ n) (hLN : 0 < LN) (hLM : 0 < LM)
    (hN : (2 : ℤ) ^ LN ≡ 1 [ZMOD (2 * (n : ℤ) + 1)])
    (hM : (2 : ℤ) ^ LM ≡ 1 [ZMOD (2 * (n : ℤ) - 1)]) :
    2 * n - 2 ≤ (goodSet n 1).card + LN * LM := by
  have h1 := good_add_bad n 1 hn
  have h2 := bad1_card_le n LN LM hLN hLM hN hM
  omega

/-- If the level-1 test passes at `n`, then `(2n - 2) · log₂ n ≤ 4n + LN · LM · log₂ n`. -/
theorem order_product_of_level1 (n LN LM : ℕ) (hn : 1 ≤ n) (hLN : 0 < LN) (hLM : 0 < LM)
    (hN : (2 : ℤ) ^ LN ≡ 1 [ZMOD (2 * (n : ℤ) + 1)])
    (hM : (2 : ℤ) ^ LM ≡ 1 [ZMOD (2 * (n : ℤ) - 1)])
    (hG : (goodSet n 1).card * Nat.log 2 n ≤ 4 * n) :
    (2 * n - 2) * Nat.log 2 n ≤ 4 * n + LN * LM * Nat.log 2 n := by
  have h := Nat.mul_le_mul_right (Nat.log 2 n) (good1_card_ge n LN LM hn hLN hLM hN hM)
  rw [add_mul] at h
  omega

end OeisA399658


#print axioms OeisA399658.conj_of_coset_hits
#print axioms OeisA399658.a_le_bad0
#print axioms OeisA399658.a_ge_bad0_sub
#print axioms OeisA399658.bad1_card_le
#print axioms OeisA399658.good1_card_ge
#print axioms OeisA399658.order_product_of_level1
