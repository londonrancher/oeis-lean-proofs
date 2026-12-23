import Mathlib

/-!
# OEIS A402341: 2-adic valuation of central coefficients of `(1 + x + ⋯ + x^(2^m-1))^n`

For even `n`, the 2-adic valuation of the central coefficient of `(1 + x + ⋯ + x^15)^n`
is the binary digit sum of `15 n / 2` (conjectured in OEIS A402341, Nov 2026).
We prove it with `16` replaced by any `2^m`, and more generally for
`∏ (1 + x^(2^i))^(2 r_i)`.

The conjecture and the `2^m` case were first proved by Wang Cheng Wei (Dec 2026,
https://github.com/david0041887/OeisProofs). This is an independent second proof by
Michael Archuleta; the product form is not stated there.
-/

open Polynomial

namespace A402341

/-- Binary digit sum. -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

lemma s2_factorial (n : ℕ) : padicValNat 2 n.factorial + s2 n = n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  have h2 := Nat.digit_sum_le 2 n
  unfold s2
  omega

lemma s2_add_le (a b : ℕ) : s2 (a + b) ≤ s2 a + s2 b := by
  have hd := Nat.factorial_mul_factorial_dvd_factorial_add a b
  have h := (padicValNat_dvd_iff_le (p := 2) (Nat.factorial_ne_zero (a + b))).1
    (pow_padicValNat_dvd.trans hd)
  rw [padicValNat.mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)] at h
  have := s2_factorial a
  have := s2_factorial b
  have := s2_factorial (a + b)
  omega

lemma s2_two_pow (k : ℕ) : s2 (2 ^ k) = 1 := by
  induction k with
  | zero => simp [s2]
  | succ k ih =>
    unfold s2 at *
    rw [Nat.digits_def' (by norm_num) (by positivity), pow_succ, Nat.mul_mod_left,
      Nat.mul_div_cancel _ (by norm_num), List.sum_cons, ih]

lemma padicValNat_centralBinom (k : ℕ) : padicValNat 2 k.centralBinom = s2 k := by
  have h := congrArg (padicValNat 2) (Nat.choose_mul_factorial_mul_factorial
    (show k ≤ 2 * k by omega))
  rw [show 2 * k - k = k by omega, padicValNat.mul, padicValNat.mul,
    padicValNat_factorial_mul] at h
  · have := s2_factorial k
    rw [Nat.centralBinom]
    omega
  all_goals first
    | exact Nat.factorial_ne_zero _
    | exact (Nat.choose_pos (by omega)).ne'
    | exact mul_ne_zero (Nat.choose_pos (by omega)).ne' (Nat.factorial_ne_zero _)

/-- The error module: integer combinations of
`2^(s2 d + 1) x^d (1+x)^(2(K-d))`, `1 ≤ d ≤ K`. -/
noncomputable def M (K : ℕ) : Submodule ℤ ℤ[X] :=
  Submodule.span ℤ {f | ∃ d, 1 ≤ d ∧ d ≤ K ∧
    f = 2 ^ (s2 d + 1) * X ^ d * (1 + X) ^ (2 * (K - d))}

lemma mem_M {K d e : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ K) (he : s2 d + 1 ≤ e) :
    (2 ^ e * X ^ d * (1 + X) ^ (2 * (K - d)) : ℤ[X]) ∈ M K := by
  have hg : (2 ^ (s2 d + 1) * X ^ d * (1 + X) ^ (2 * (K - d)) : ℤ[X]) ∈ M K :=
    Submodule.subset_span ⟨d, h1, h2, rfl⟩
  have := (M K).smul_mem ((2 : ℤ) ^ (e - (s2 d + 1))) hg
  convert this using 1
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [Nat.add_sub_cancel_left, smul_eq_C_mul]
  simp only [map_pow, map_ofNat]
  ring

lemma M_mul {K L : ℕ} {f g : ℤ[X]} (hf : f ∈ M K) (hg : g ∈ M L) : f * g ∈ M (K + L) := by
  have h : M K * M L ≤ M (K + L) := by
    conv_lhs => unfold M
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨d, h1, h2, rfl⟩, _, ⟨e, h3, h4, rfl⟩, rfl⟩
    have hs := s2_add_le d e
    have := mem_M (K := K + L) (d := d + e) (e := s2 d + 1 + (s2 e + 1))
      (by omega) (by omega) (by omega)
    rw [SetLike.mem_coe]
    convert this using 1
    rw [show 2 * (K + L - (d + e)) = 2 * (K - d) + 2 * (L - e) by omega]
    simp only [pow_add]
    ring
  exact h (Submodule.mul_mem_mul hf hg)

lemma pow_mul_M {K : ℕ} (L : ℕ) {f : ℤ[X]} (hf : f ∈ M K) :
    (1 + X) ^ (2 * L) * f ∈ M (L + K) := by
  unfold M at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, h1, h2, rfl⟩ := hx
    have := mem_M (K := L + K) (d := d) h1 (by omega) le_rfl
    convert this using 1
    rw [show 2 * (L + K - d) = 2 * L + 2 * (K - d) by omega, pow_add]
    ring
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact (M _).add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact (M _).smul_mem a hx

/-- `F` is `(1+x)^(2K)` up to the error module. -/
def Good (K : ℕ) (F : ℤ[X]) : Prop := F - (1 + X) ^ (2 * K) ∈ M K

lemma Good.mul {K L : ℕ} {F G : ℤ[X]} (hF : Good K F) (hG : Good L G) :
    Good (K + L) (F * G) := by
  unfold Good at *
  have h1 := M_mul hF hG
  have h2 := pow_mul_M K hG
  have h3 := pow_mul_M L hF
  rw [add_comm L K] at h3
  convert (M (K + L)).add_mem ((M (K + L)).add_mem h1 h2) h3 using 1
  rw [mul_add, pow_add]
  ring

lemma good_one : Good 0 1 := by simp [Good]

lemma Good.pow {K : ℕ} {F : ℤ[X]} (hF : Good K F) (r : ℕ) : Good (r * K) (F ^ r) := by
  induction r with
  | zero => simpa using good_one
  | succ r ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hF

/-- Key lemma: `(1 + x^(2^i))^2` is good. -/
lemma good_sq (i : ℕ) : Good (2 ^ i) ((1 + X ^ 2 ^ i) ^ 2) := by
  induction i with
  | zero => simp [Good]
  | succ i ih =>
    have hN : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hs := s2_two_pow i
    have hs' := s2_two_pow (i + 1)
    have e2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
    rw [e2] at hs' ⊢
    generalize 2 ^ i = N at *
    -- `4 x^N ∈ M N`, `4 x^(2N) ∈ M (2N)`
    have a1 : (2 ^ 2 * X ^ N * (1 + X) ^ (2 * (N - N)) : ℤ[X]) ∈ M N :=
      mem_M hN le_rfl (by omega)
    have a2 : (2 ^ 2 * X ^ (N + N) * (1 + X) ^ (2 * (N + N - (N + N))) : ℤ[X]) ∈ M (N + N) :=
      mem_M (by omega) le_rfl (by omega)
    have b1 := ih.mul ih
    have b2 := M_mul a1 ih
    have b3 := pow_mul_M N a1
    unfold Good at *
    convert (M (N + N)).add_mem ((M (N + N)).sub_mem ((M (N + N)).sub_mem b1 b2) b3) a2 using 1
    simp only [Nat.sub_self, mul_zero, pow_zero, mul_one, pow_add]
    ring

lemma coeff_term {K d : ℕ} (h : d ≤ K) (e : ℕ) :
    (2 ^ e * X ^ d * (1 + X) ^ (2 * (K - d)) : ℤ[X]).coeff K
      = 2 ^ e * ((K - d).centralBinom : ℤ) := by
  have : (2 ^ e * X ^ d * (1 + X) ^ (2 * (K - d)) : ℤ[X])
      = C (2 ^ e) * ((1 + X) ^ (2 * (K - d)) * X ^ d) := by
    simp only [map_pow, map_ofNat]; ring
  rw [this, coeff_C_mul]
  conv_lhs => rw [show K = (K - d) + d by omega]
  rw [Nat.add_sub_cancel, coeff_mul_X_pow, coeff_one_add_X_pow, Nat.centralBinom]

lemma two_pow_s2_dvd (k : ℕ) : 2 ^ s2 k ∣ k.centralBinom := by
  rw [← padicValNat_centralBinom]; exact pow_padicValNat_dvd

lemma coeff_M {K : ℕ} {f : ℤ[X]} (hf : f ∈ M K) : (2 : ℤ) ^ (s2 K + 1) ∣ f.coeff K := by
  unfold M at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, h1, h2, rfl⟩ := hx
    rw [coeff_term h2]
    have hs := s2_add_le d (K - d)
    rw [show d + (K - d) = K by omega] at hs
    have hc : (2 : ℤ) ^ s2 (K - d) ∣ ((K - d).centralBinom : ℤ) := by
      exact_mod_cast two_pow_s2_dvd (K - d)
    calc (2 : ℤ) ^ (s2 K + 1) ∣ 2 ^ (s2 d + 1 + s2 (K - d)) := pow_dvd_pow _ (by omega)
      _ = 2 ^ (s2 d + 1) * 2 ^ s2 (K - d) := pow_add _ _ _
      _ ∣ _ := mul_dvd_mul_left _ hc
  | zero => simp
  | add x y _ _ hx hy => rw [coeff_add]; exact dvd_add hx hy
  | smul a x _ hx => rw [coeff_smul, smul_eq_mul]; exact hx.mul_left a

lemma Good.padicVal {K : ℕ} {F : ℤ[X]} (hF : Good K F) :
    F.coeff K ≠ 0 ∧ padicValInt 2 (F.coeff K) = s2 K := by
  have h := coeff_M hF
  rw [coeff_sub, coeff_one_add_X_pow] at h
  change _ ∣ _ - ((K.centralBinom : ℕ) : ℤ) at h
  have hc0 : K.centralBinom ≠ 0 := Nat.centralBinom_ne_zero K
  have hv := padicValNat_centralBinom K
  have hd : (2 : ℤ) ^ s2 K ∣ (K.centralBinom : ℤ) := by exact_mod_cast two_pow_s2_dvd K
  have hnd : ¬ (2 : ℤ) ^ (s2 K + 1) ∣ (K.centralBinom : ℤ) := by
    intro h'
    have h'' : 2 ^ (s2 K + 1) ∣ K.centralBinom := by exact_mod_cast h'
    have := (padicValNat_dvd_iff_le (p := 2) hc0).1 h''
    omega
  have hnd' : ¬ (2 : ℤ) ^ (s2 K + 1) ∣ F.coeff K := fun h' => hnd (by
    simpa using dvd_sub h' h)
  have hd' : (2 : ℤ) ^ s2 K ∣ F.coeff K := by
    simpa using dvd_add ((pow_dvd_pow _ (Nat.le_succ _)).trans h) hd
  have h0 : F.coeff K ≠ 0 := fun h0 => hnd' (h0 ▸ dvd_zero _)
  refine ⟨h0, le_antisymm ?_ ?_⟩
  · by_contra hlt
    exact hnd' ((padicValInt_dvd_iff (p := 2) _ _).2 (Or.inr (by omega)))
  · exact ((padicValInt_dvd_iff (p := 2) _ _).1 hd').resolve_left h0

/-- **General theorem.** For any `r₀, …, r_{m-1}`, the central coefficient of
`∏ (1 + x^(2^i))^(2 r_i)` has 2-adic valuation the binary digit sum of `∑ r_i 2^i`. -/
theorem padicVal_central_prod (m : ℕ) (r : ℕ → ℕ) :
    (∏ i ∈ Finset.range m, (1 + X ^ 2 ^ i : ℤ[X]) ^ (2 * r i)).coeff
        (∑ i ∈ Finset.range m, r i * 2 ^ i) ≠ 0 ∧
    padicValInt 2 ((∏ i ∈ Finset.range m, (1 + X ^ 2 ^ i : ℤ[X]) ^ (2 * r i)).coeff
        (∑ i ∈ Finset.range m, r i * 2 ^ i)) = s2 (∑ i ∈ Finset.range m, r i * 2 ^ i) := by
  apply Good.padicVal
  induction m with
  | zero => simpa using good_one
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, pow_mul]
    exact ih.mul ((good_sq m).pow (r m))

lemma prod_eq_geom (m : ℕ) :
    ∏ i ∈ Finset.range m, (1 + X ^ 2 ^ i : ℤ[X]) = ∑ j ∈ Finset.range (2 ^ m), X ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, pow_succ, mul_two, Finset.sum_range_add, mul_add, mul_one,
      Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The central coefficient of `(1 + x + ⋯ + x^(q-1))^n`. -/
noncomputable def central (q n : ℕ) : ℤ :=
  ((∑ j ∈ Finset.range q, X ^ j : ℤ[X]) ^ n).coeff ((q - 1) * n / 2)

/-- For every `m` and every even `n`, the central coefficient of
`(1 + x + ⋯ + x^(2^m-1))^n` has 2-adic valuation the binary digit sum of `(2^m-1) n / 2`. -/
theorem padicVal_central (m n : ℕ) (hn : Even n) :
    central (2 ^ m) n ≠ 0 ∧
    padicValInt 2 (central (2 ^ m) n) = (Nat.digits 2 ((2 ^ m - 1) * n / 2)).sum := by
  obtain ⟨r, rfl⟩ := hn
  have h := padicVal_central_prod m (fun _ => r)
  have e : ∑ i ∈ Finset.range m, r * 2 ^ i = (2 ^ m - 1) * (r + r) / 2 := by
    rw [← Finset.mul_sum, Nat.geomSum_eq le_rfl, ← two_mul,
      show (2 ^ m - 1) * (2 * r) = 2 * (r * (2 ^ m - 1)) by ring]
    simp
  rw [Finset.prod_pow, prod_eq_geom, e, two_mul] at h
  exact h

/-- **The OEIS A402341 conjecture.** -/
theorem A402341_conjecture (n : ℕ) (hn : Even n) :
    padicValInt 2 (((∑ j ∈ Finset.range 16, X ^ j : ℤ[X]) ^ n).coeff (15 * n / 2))
      = (Nat.digits 2 (15 * n / 2)).sum :=
  (padicVal_central 4 n hn).2

end A402341

