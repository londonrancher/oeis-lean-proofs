import Mathlib

/-!
# A quadratic lower bound for the orders of `2` modulo `2^k ± 3`

Modulo `m = 2^k + 3` we have `2^k ≡ -3`, and modulo `m = 2^k - 3` we have `2^k ≡ 3`. So in
either case `±3` is a power of `2` modulo `m`, and hence so is every `2^a (±3)^b`. Those with
`2 · 2^a 3^b < m` are pairwise distinct modulo `m`, so the order of `2` modulo `m` is at least
the number of pairs `(a, b)` with `2 · 2^a 3^b < m`, which is about `(log 2 / (2 log 3)) k²`.

We state everything for exponents `L > 0` with `2^L ≡ 1 (mod m)` (in particular the order),
matching `order_bound_of_conj` in `Barrier.lean`. The explicit corollary gives
`L ≥ ⌊(k+1)/2⌋ · ⌊(k+1)/4⌋` for both moduli.
-/

namespace OeisA399658

/-- Unique factorization for `2^a 3^b`. -/
lemma two_three_inj {a b c d : ℕ} (h : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d) : a = c ∧ b = d := by
  have h2 := congrArg (fun n => Nat.factorization n 2) h
  have h3 := congrArg (fun n => Nat.factorization n 3) h
  simp [Nat.factorization_mul, Nat.prime_two.factorization,
    Nat.prime_three.factorization] at h2 h3
  exact ⟨h2, h3⟩

/-- The set of pairs `(a, b)`, `a, b < B`, with `2 · 2^a 3^b < m`. -/
def smallPairs (m : ℤ) (B : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range B ×ˢ Finset.range B).filter (fun p => 2 * ((2 : ℤ) ^ p.1 * 3 ^ p.2) < m)

lemma pow_mod_period {m : ℤ} {L : ℕ} (h1 : (2 : ℤ) ^ L ≡ 1 [ZMOD m]) (x : ℕ) :
    (2 : ℤ) ^ x ≡ 2 ^ (x % L) [ZMOD m] := by
  conv_lhs => rw [← Nat.div_add_mod x L, pow_add, pow_mul]
  have := (h1.pow (x / L)).mul_right ((2 : ℤ) ^ (x % L))
  simpa using this

/-- **Main lemma.** If `2^k ≡ u (mod m)` with `u = ±3` and `2^L ≡ 1 (mod m)`, `L > 0`, then
`L` is at least the number of pairs `(a, b)` with `2 · 2^a 3^b < m`. -/
theorem card_smallPairs_le (k L B : ℕ) (m u : ℤ) (hu : u = 3 ∨ u = -3)
    (hk : (2 : ℤ) ^ k ≡ u [ZMOD m]) (hL : 0 < L) (h1 : (2 : ℤ) ^ L ≡ 1 [ZMOD m]) :
    (smallPairs m B).card ≤ L := by
  have hau : |u| = 3 := by rcases hu with rfl | rfl <;> norm_num
  let g : ℕ × ℕ → ℤ := fun p => (2 ^ p.1 * u ^ p.2) % m
  let T : Finset ℤ := (Finset.range L).image (fun j => (2 : ℤ) ^ j % m)
  have hT : T.card ≤ L := by
    simpa using Finset.card_image_le (s := Finset.range L) (f := fun j => (2 : ℤ) ^ j % m)
  -- `g` maps small pairs into `T`
  have hmaps : ∀ p ∈ smallPairs m B, g p ∈ T := by
    intro p _
    refine Finset.mem_image.2 ⟨(p.1 + k * p.2) % L, Finset.mem_range.2 (Nat.mod_lt _ hL), ?_⟩
    have e1 : (2 : ℤ) ^ (p.1 + k * p.2) ≡ 2 ^ p.1 * u ^ p.2 [ZMOD m] := by
      rw [pow_add, pow_mul]
      exact (hk.pow p.2).mul_left _
    exact ((pow_mod_period h1 _).symm.trans e1)
  -- `g` is injective on small pairs
  have habs : ∀ p : ℕ × ℕ, |(2 : ℤ) ^ p.1 * u ^ p.2| = 2 ^ p.1 * 3 ^ p.2 := by
    intro p; rw [abs_mul, abs_pow, abs_pow, hau]; norm_num
  have hinj : Set.InjOn g (smallPairs m B) := by
    intro p hp q hq hpq
    simp only [smallPairs, Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
    have hd : m ∣ (2 ^ p.1 * u ^ p.2) - (2 ^ q.1 * u ^ q.2) :=
      Int.ModEq.dvd (show (2 ^ q.1 * u ^ q.2 : ℤ) ≡ 2 ^ p.1 * u ^ p.2 [ZMOD m] from hpq.symm)
    have hlt : |(2 ^ p.1 * u ^ p.2 : ℤ) - (2 ^ q.1 * u ^ q.2)| < m := by
      have := abs_sub (2 ^ p.1 * u ^ p.2 : ℤ) (2 ^ q.1 * u ^ q.2)
      rw [habs p, habs q] at this
      linarith [hp.2, hq.2]
    have heq : (2 ^ p.1 * u ^ p.2 : ℤ) = 2 ^ q.1 * u ^ q.2 :=
      sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hd hlt)
    have hn : ((2 ^ p.1 * 3 ^ p.2 : ℕ) : ℤ) = ((2 ^ q.1 * 3 ^ q.2 : ℕ) : ℤ) := by
      push_cast
      rw [← habs p, ← habs q, heq]
    obtain ⟨h1', h2'⟩ := two_three_inj (Nat.cast_injective hn)
    exact Prod.ext h1' h2'
  exact (Finset.card_le_card_of_injOn g hmaps hinj).trans hT

/-- Order bound modulo `2^k + 3`. -/
theorem card_smallPairs_le_plus (k L B : ℕ) (hL : 0 < L)
    (h1 : (2 : ℤ) ^ L ≡ 1 [ZMOD (2 ^ k + 3)]) :
    (smallPairs (2 ^ k + 3) B).card ≤ L :=
  card_smallPairs_le k L B _ (-3) (Or.inr rfl)
    (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩) hL h1

/-- Order bound modulo `2^k - 3`. -/
theorem card_smallPairs_le_minus (k L B : ℕ) (hL : 0 < L)
    (h1 : (2 : ℤ) ^ L ≡ 1 [ZMOD (2 ^ k - 3)]) :
    (smallPairs (2 ^ k - 3) B).card ≤ L :=
  card_smallPairs_le k L B _ 3 (Or.inl rfl)
    (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩) hL h1

/-- The rectangle `a < ⌊(k+1)/2⌋`, `b < ⌊(k+1)/4⌋` consists of small pairs for both moduli. -/
lemma rect_subset (k : ℕ) (hk : 2 ≤ k) (s : ℤ) (hs : s = 3 ∨ s = -3) :
    Finset.range ((k + 1) / 2) ×ˢ Finset.range ((k + 1) / 4) ⊆ smallPairs (2 ^ k + s) k := by
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨ha, hb⟩ := hp
  simp only [smallPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  -- 2 · 2^a · 3^b ≤ 2 · 2^a · 4^b = 2^(1+a+2b) ≤ 2^(k-1) < 2^k - 3
  have hexp : 1 + p.1 + 2 * p.2 ≤ k - 1 := by omega
  have h3 : (3 : ℤ) ^ p.2 ≤ 2 ^ (2 * p.2) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hle : 2 * ((2 : ℤ) ^ p.1 * 3 ^ p.2) ≤ 2 ^ (k - 1) := by
    calc 2 * ((2 : ℤ) ^ p.1 * 3 ^ p.2) ≤ 2 * (2 ^ p.1 * 2 ^ (2 * p.2)) := by gcongr
      _ = 2 ^ (1 + p.1 + 2 * p.2) := by ring
      _ ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) hexp
  have hk' : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h4 : (4 : ℤ) ≤ 2 ^ (k - 1) := by
    have : (2 : ℤ) ^ 1 ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rcases Nat.lt_or_ge k 3 with h | h
    · -- k = 2: the rectangle is empty in the b-direction
      exfalso; omega
    · have : (2 : ℤ) ^ 2 ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  rcases hs with rfl | rfl <;> linarith

/-- **Explicit quadratic bound.** For `k ≥ 2`, every `L > 0` with `2^L ≡ 1 (mod 2^k ± 3)`
(in particular the order of `2`) satisfies `L ≥ ⌊(k+1)/2⌋ · ⌊(k+1)/4⌋`. -/
theorem order_ge_quadratic (k L : ℕ) (hk : 2 ≤ k) (s : ℤ) (hs : s = 3 ∨ s = -3)
    (hL : 0 < L) (h1 : (2 : ℤ) ^ L ≡ 1 [ZMOD (2 ^ k + s)]) :
    ((k + 1) / 2) * ((k + 1) / 4) ≤ L := by
  have hc := Finset.card_le_card (rect_subset k hk s hs)
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hc
  refine hc.trans ?_
  rcases hs with rfl | rfl
  · exact card_smallPairs_le k L k _ (-3) (Or.inr rfl)
      (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩) hL h1
  · exact card_smallPairs_le k L k _ 3 (Or.inl rfl)
      (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩) hL h1

/-- Product form, as it enters the barrier of `Barrier.lean`. -/
theorem order_product_ge_quartic (k L0 L3 : ℕ) (hk : 2 ≤ k)
    (hL0 : 0 < L0) (h0 : (2 : ℤ) ^ L0 ≡ 1 [ZMOD (2 ^ k + 3)])
    (hL3 : 0 < L3) (h3 : (2 : ℤ) ^ L3 ≡ 1 [ZMOD (2 ^ k - 3)]) :
    (((k + 1) / 2) * ((k + 1) / 4)) ^ 2 ≤ L0 * L3 := by
  have a := order_ge_quadratic k L0 hk 3 (Or.inl rfl) hL0 h0
  have b := order_ge_quadratic k L3 hk (-3) (Or.inr rfl) hL3 (by simpa [sub_eq_add_neg] using h3)
  rw [sq]; exact Nat.mul_le_mul a b

end OeisA399658

#print axioms OeisA399658.card_smallPairs_le
#print axioms OeisA399658.order_product_ge_quartic
