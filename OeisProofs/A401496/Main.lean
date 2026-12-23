import Mathlib

/-!
# OEIS A401496: labeled Riordan graphs whose complement is also a Riordan graph

A401496(n) is the number of labeled Riordan graphs on `n` vertices whose complement, with the
same labels, is again a labeled Riordan graph. A Riordan graph (OEIS A401493, after Cheon, Jung,
Kitaev and Mojallal, LAA 579 (2019)) is a simple graph whose strictly lower adjacency triangle is
the binary Riordan matrix `(g, f)` of order `n - 1`, for some power series `g, f` over GF(2) with
`f(0) = 0`.

The page (Mwafise, Oct 2026) conjectures closed forms. We prove them:

* `A401496_a_odd`  : `7 * a(2k+1) = 3 * 8^k + 4`        (all `k`),
* `A401496_a_even` : `7 * a(2k) = 10 * 8^(k-1) + 4`      (`k ≥ 1`),
* `A401496_rec`    : `a(n) = 8 * a(n-2) - 4`             (`n ≥ 3`),
* `A401496_diff`, `A401496_sum` : `a(n+1) - a(n) = 2^⌊3(n-1)/2⌋` and the summed form,

where `graphCount N = a(N+1)` counts graphs on `Fin (N+1)` directly in the OEIS wording.

Outline. `graphCount_eq` turns graphs into `N × N` matrices (`count`). Complementing is
`M ↦ L + M` with `L` the all-ones lower triangle, an involution swapping `M₀₀ = 0` and `1`,
so `count = 2 * #{good M with M₀₀ = 1}`. Those `M` are exactly the blocks `Φ a b` of
`(g, f) = (a, t·b)` with `a₀ = 1` (`riordan_param`, `Φ_inj`). For them, `L + M` is Riordan iff
(`char_good`) with `u = b - 1` and `δ = 1/(1-t) + g`: either `t^(N-1) ∣ u`, or `u` has exact
order `m < N-1` and `δ` has a nonzero coefficient below `2m + 3 - N`. Counting these
(`card_S`) gives `count (n+1) = 2 f(n)` with `f(n+2) + 2 = 8 f(n)` (`f_rec`).

Proof and formalization: Michael Archuleta, Dec 2026.
-/

open PowerSeries Finset

namespace A401496

noncomputable section

abbrev R := ZMod 2

/-- The all-ones series `1/(1-t)`. -/
def ones : PowerSeries R := mk fun _ => 1

@[simp] lemma coeff_ones (i : ℕ) : coeff i ones = 1 := by simp [ones]
@[simp] lemma constantCoeff_ones : constantCoeff ones = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_ones]

lemma two_eq : (2 : PowerSeries R) = 0 := by
  calc (2 : PowerSeries R) = C (2 : R) := (map_ofNat C 2).symm
    _ = C 0 := congrArg C (by decide)
    _ = 0 := map_zero C

lemma isUnit_of_cc {w : PowerSeries R} (h : constantCoeff w = 1) : IsUnit w := by
  rw [isUnit_iff_constantCoeff, h]; exact isUnit_one

lemma ones_unit : IsUnit ones := isUnit_of_cc constantCoeff_ones

lemma dvd_of_mul_unit {k : ℕ} {y w : PowerSeries R} (hw : IsUnit w) (h : X^k ∣ y * w) :
    X^k ∣ y := hw.dvd_mul_right.mp h

lemma X_pow_cancel {k m : ℕ} {y : PowerSeries R} (h : X^(m+k) ∣ X^m * y) : X^k ∣ y := by
  rw [pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero m X_ne_zero)).mp h

lemma isUnit_of_not_dvd {m : ℕ} {u w : PowerSeries R} (hu : u = X^m * w)
    (hn : ¬ X^(m+1) ∣ u) : IsUnit w := by
  rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  intro h0
  apply hn
  obtain ⟨w', hw'⟩ := X_dvd_iff.mpr h0
  exact ⟨w', by rw [hu, hw', pow_succ, mul_assoc]⟩

lemma X_pow_dvd_sub_iff {N : ℕ} {A B : PowerSeries R} :
    X^N ∣ A - B ↔ ∀ r < N, coeff r A = coeff r B := by
  rw [X_pow_dvd_iff]; simp [sub_eq_zero]

/-- Valuation form of the solvability condition. -/
theorem core (n : ℕ) (hn : 1 ≤ n) (u δ : PowerSeries R) :
    (∃ ψ, X^n ∣ ones*u - ψ*δ ∧ X^(n-1) ∣ ψ*u) ↔
    (X^n ∣ u ∨ ∃ m < n, X^m ∣ u ∧ ¬ X^(m+1) ∣ u ∧ ∃ i, i + n ≤ 2*m+1 ∧ coeff i δ ≠ 0) := by
  classical
  constructor
  · rintro ⟨ψ, h1, h2⟩
    by_cases hu : X^n ∣ u
    · exact Or.inl hu
    right
    have hex : ∃ m, ¬ X^(m+1) ∣ u := ⟨n-1, by rwa [Nat.sub_add_cancel hn]⟩
    have hm1 : ¬ X^(Nat.find hex+1) ∣ u := Nat.find_spec hex
    have hm2 : X^(Nat.find hex) ∣ u := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0]; simp
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        push Not at this
        rwa [Nat.sub_add_cancel hpos] at this
    have hmn : Nat.find hex < n := by
      have := Nat.find_min' hex (show ¬ X^(n-1+1) ∣ u by rwa [Nat.sub_add_cancel hn])
      omega
    refine ⟨Nat.find hex, hmn, hm2, hm1, ?_⟩
    generalize Nat.find hex = m at hm1 hm2 hmn
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw⟩ := hm2
    have hwu : IsUnit w := isUnit_of_not_dvd hw hm1
    have hδ : X^(2*m+2-n) ∣ δ := by
      rw [X_pow_dvd_iff]; intro i hi; exact hcon i (by omega)
    have hψ : X^(n-1-m) ∣ ψ := by
      have : X^(m + (n-1-m)) ∣ X^m * (ψ * w) := by
        rw [show m + (n-1-m) = n-1 by omega, show X^m * (ψ*w) = ψ * (X^m*w) by ring, ← hw]
        exact h2
      exact dvd_of_mul_unit hwu (X_pow_cancel this)
    have h3 : X^(m+1) ∣ ψ*δ := by
      have := mul_dvd_mul hψ hδ
      rw [← pow_add] at this
      exact (pow_dvd_pow X (by omega)).trans this
    have h4 : X^(m+1) ∣ u * ones := by
      have h5 : X^(m+1) ∣ ones*u - ψ*δ := (pow_dvd_pow X (by omega)).trans h1
      have := dvd_add h5 h3
      rw [mul_comm]; simpa using this
    exact hm1 (dvd_of_mul_unit ones_unit h4)
  · rintro (hu | ⟨m, hmn, ⟨w, hw⟩, hm1, i, hi, hδi⟩)
    · refine ⟨0, ?_, by simp⟩
      simpa using dvd_mul_of_dvd_right hu ones
    · have hwu : IsUnit w := isUnit_of_not_dvd hw hm1
      have hex : ∃ a, coeff a δ ≠ 0 := ⟨i, hδi⟩
      have ha : coeff (Nat.find hex) δ ≠ 0 := Nat.find_spec hex
      have hai : Nat.find hex ≤ i := Nat.find_min' hex hδi
      have hXa : X^(Nat.find hex) ∣ δ := by
        rw [X_pow_dvd_iff]; intro j hj
        by_contra hne; exact Nat.find_min hex hj hne
      generalize Nat.find hex = a at ha hai hXa
      obtain ⟨e, he⟩ := hXa
      have heu : IsUnit e := by
        rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
        intro h0; apply ha
        rw [he, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
          coeff_zero_eq_constantCoeff_apply, h0]
      obtain ⟨ei, hei⟩ := heu.exists_left_inv
      refine ⟨X^(m-a) * w * ones * ei, ?_, ?_⟩
      · have hz : ones*u - X^(m-a) * w * ones * ei * δ = 0 := by
          rw [hw, he]
          have hx : (X:PowerSeries R)^m = X^(m-a) * X^a := by
            rw [← pow_add]; congr 1; omega
          rw [hx]
          linear_combination (-(X^(m-a) * w * ones * X^a)) * hei
        rw [hz]; exact dvd_zero _
      · rw [hw]
        have : X^(m-a) * w * ones * ei * (X^m * w)
            = X^((m-a)+m) * (w*ones*ei*w) := by ring
        rw [this]
        exact (pow_dvd_pow X (by omega)).trans (dvd_mul_right _ _)

theorem step4 (n : ℕ) (hn : 1 ≤ n) (g φ : PowerSeries R) (hg : constantCoeff g = 1) :
    (∃ Ψ : PowerSeries R, ∀ c < n, X^(n-c) ∣ (ones + g*φ^(c+1)) - Ψ * (ones + g*φ^c)) ↔
    (constantCoeff φ = 1 ∧ ∃ ψ, X^n ∣ ones*(φ-1) - ψ*(ones+g) ∧ X^(n-1) ∣ ψ*(φ-1)) := by
  have key : ∀ (Ψ : PowerSeries R) (c : ℕ), (ones + g*φ^(c+1)) - Ψ * (ones + g*φ^c)
      = (ones*(φ-1) - (Ψ+φ)*(ones+g)) - (Ψ+φ)*g*(φ^c - 1) := by
    intro Ψ c
    linear_combination (ones + g*φ^(c+1)) * two_eq
  constructor
  · rintro ⟨Ψ, hΨ⟩
    have h0 := hΨ 0 (by omega)
    have hX : X ∣ (ones + g*φ^(0+1)) - Ψ * (ones + g*φ^0) :=
      (dvd_pow_self X (by omega : n - 0 ≠ 0)).trans h0
    rw [X_dvd_iff] at hX
    simp only [map_sub, map_add, map_mul, constantCoeff_ones, hg, zero_add, pow_one,
      pow_zero, mul_one, one_mul] at hX
    have hφ : constantCoeff φ = 1 := by
      revert hX; generalize constantCoeff φ = x; generalize constantCoeff Ψ = y
      revert x y; decide
    have hA : X^n ∣ ones*(φ-1) - (Ψ+φ)*(ones+g) := by
      have := hΨ 0 (by omega); rw [key] at this; simpa using this
    refine ⟨hφ, Ψ+φ, hA, ?_⟩
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · rw [show n - 1 = 0 by omega, pow_zero]; exact one_dvd _
    · have h1 := hΨ 1 (by omega)
      rw [key, pow_one] at h1
      have hA' : X^(n-1) ∣ ones*(φ-1) - (Ψ+φ)*(ones+g) :=
        (pow_dvd_pow X (by omega)).trans hA
      have := dvd_sub hA' h1
      rw [sub_sub_cancel, show (Ψ+φ)*g*(φ-1) = (Ψ+φ)*(φ-1)*g by ring] at this
      exact dvd_of_mul_unit (isUnit_of_cc hg) this
  · rintro ⟨-, ψ, h1, h2⟩
    refine ⟨ψ - φ, fun c hc => ?_⟩
    rw [key, show ψ - φ + φ = ψ by ring]
    apply dvd_sub
    · exact (pow_dvd_pow X (by omega)).trans h1
    · rcases Nat.eq_zero_or_pos c with rfl | hc0
      · simp
      · obtain ⟨k, hk⟩ : φ - 1 ∣ φ^c - 1 := by simpa using sub_dvd_pow_sub_pow φ 1 c
        rw [hk, show ψ * g * ((φ-1)*k) = ψ*(φ-1) * (g*k) by ring]
        exact ((pow_dvd_pow X (by omega)).trans h2).mul_right _

theorem step3 (n : ℕ) (E : ℕ → PowerSeries R) :
    (∃ F : PowerSeries R, constantCoeff F = 0 ∧
      ∀ c, c+1 < n+1 → X^(n+1) ∣ X^(c+1) * E (c+1) - F * (X^c * E c)) ↔
    (∃ Ψ : PowerSeries R, ∀ c < n, X^(n-c) ∣ E (c+1) - Ψ * E c) := by
  constructor
  · rintro ⟨F, hF0, hF⟩
    obtain ⟨Ψ, rfl⟩ : ∃ Ψ, F = X * Ψ := ⟨_, by
      have := sub_const_eq_X_mul_shift F
      rwa [hF0, map_zero, sub_zero] at this⟩
    refine ⟨Ψ, fun c hc => ?_⟩
    have := hF c (by omega)
    rw [show X^(c+1) * E (c+1) - X * Ψ * (X^c * E c) = X^(c+1) * (E (c+1) - Ψ * E c) by ring,
        show n + 1 = (c+1) + (n-c) by omega] at this
    exact X_pow_cancel this
  · rintro ⟨Ψ, hΨ⟩
    refine ⟨X * Ψ, by simp, fun c hc => ?_⟩
    rw [show X^(c+1) * E (c+1) - X * Ψ * (X^c * E c) = X^(c+1) * (E (c+1) - Ψ * E c) by ring,
        show n + 1 = (c+1) + (n-c) by omega, pow_add]
    exact mul_dvd_mul_left _ (hΨ c (by omega))

/-- `M` is the leading `N × N` block of a Riordan matrix `(g, f)` over `ZMod 2`. -/
def IsRiordan (N : ℕ) (M : Matrix (Fin N) (Fin N) R) : Prop :=
  ∃ g f : PowerSeries R, constantCoeff f = 0 ∧
    ∀ r c : Fin N, M r c = coeff (r : ℕ) (g * f ^ (c : ℕ))

theorem step1 (N : ℕ) (T : Matrix (Fin N) (Fin N) R) (D : ℕ → PowerSeries R)
    (hT : ∀ r c : Fin N, T r c = coeff (r:ℕ) (D c)) :
    IsRiordan N T ↔ ∃ F : PowerSeries R, constantCoeff F = 0 ∧
      ∀ c, c+1 < N → X^N ∣ D (c+1) - F * D c := by
  constructor
  · rintro ⟨g, f, hf, hgf⟩
    have hc : ∀ c < N, X^N ∣ D c - g * f^c := by
      intro c hc
      rw [X_pow_dvd_sub_iff]
      intro r hr
      have := hgf ⟨r, hr⟩ ⟨c, hc⟩
      rw [hT] at this; exact this
    refine ⟨f, hf, fun c hc' => ?_⟩
    have e : D (c+1) - f * D c = (D (c+1) - g * f^(c+1)) - f * (D c - g * f^c) := by ring
    rw [e]
    exact dvd_sub (hc _ hc') (dvd_mul_of_dvd_right (hc c (by omega)) _)
  · rintro ⟨F, hF, hrec⟩
    refine ⟨D 0, F, hF, ?_⟩
    have hc : ∀ c < N, X^N ∣ D c - D 0 * F^c := by
      intro c
      induction c with
      | zero => intro _; simp
      | succ c ih =>
        intro hc
        have e : D (c+1) - D 0 * F^(c+1) = (D (c+1) - F * D c) + F * (D c - D 0 * F^c) := by
          ring
        rw [e]
        exact dvd_add (hrec c hc) (dvd_mul_of_dvd_right (ih (by omega)) _)
    intro r c
    rw [hT]
    exact (X_pow_dvd_sub_iff.mp (hc c c.isLt)) r r.isLt

/-- Extend a coefficient vector by zeros. -/
def ext {k : ℕ} (a : Fin k → R) (j : ℕ) : R := if h : j < k then a ⟨j, h⟩ else 0

/-- The polynomial with coefficient vector `a`. -/
def toS {k : ℕ} (a : Fin k → R) : PowerSeries R := mk (ext a)

@[simp] lemma coeff_toS {k : ℕ} (a : Fin k → R) (j : ℕ) : coeff j (toS a) = ext a j := by
  simp [toS]

@[simp] lemma cc_toS {k : ℕ} (a : Fin k → R) : constantCoeff (toS a) = ext a 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_toS]

lemma ext_zero {n : ℕ} (a : Fin (n+1) → R) : ext a 0 = a 0 := by simp [ext]

/-- Lower-triangular all-ones matrix: adding it complements the lower triangle. -/
def L (N : ℕ) : Matrix (Fin N) (Fin N) R := fun r c => if (c:ℕ) ≤ r then 1 else 0

/-- The Riordan block with `g = toS a`, `f = t * toS b`. -/
def Φ (n : ℕ) (a : Fin (n+1) → R) (b : Fin n → R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  fun r c => coeff (r:ℕ) (toS a * (X * toS b)^(c:ℕ))

lemma Φ_riordan (n : ℕ) (a : Fin (n+1) → R) (b : Fin n → R) : IsRiordan (n+1) (Φ n a b) :=
  ⟨toS a, X * toS b, by simp, fun _ _ => rfl⟩

lemma congr_pow {N : ℕ} {g g' f f' : PowerSeries R} (hg : X^N ∣ g - g') (hf : X^N ∣ f - f')
    (c : ℕ) : X^N ∣ g * f^c - g' * f'^c := by
  have e : g * f^c - g' * f'^c = (g - g') * f^c + g' * (f^c - f'^c) := by ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_left hg _)
    (dvd_mul_of_dvd_right (hf.trans (sub_dvd_pow_sub_pow f f' c)) _)

lemma riordan_param (n : ℕ) (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (hM : IsRiordan (n+1) M)
    (h00 : M 0 0 = 1) : ∃ a b, a 0 = 1 ∧ Φ n a b = M := by
  obtain ⟨g, f, hf, hgf⟩ := hM
  refine ⟨fun i => coeff (i:ℕ) g, fun i => coeff ((i:ℕ)+1) f, ?_, ?_⟩
  · have := hgf 0 0; rw [h00] at this; simpa using this.symm
  · have hg : X^(n+1) ∣ g - toS (fun i : Fin (n+1) => coeff (i:ℕ) g) := by
      rw [X_pow_dvd_sub_iff]; intro r hr; simp [ext, hr]
    have hf' : X^(n+1) ∣ f - X * toS (fun i : Fin n => coeff ((i:ℕ)+1) f) := by
      rw [X_pow_dvd_sub_iff]; intro r hr
      rcases r with _ | r
      · simp [hf]
      · rw [coeff_succ_X_mul]; simp [ext, show r < n by omega]
    ext r c
    rw [hgf]
    exact ((X_pow_dvd_sub_iff.mp (congr_pow hg hf' c)) r r.isLt).symm

lemma Φ_inj (n : ℕ) (hn : 1 ≤ n) {a a' : Fin (n+1) → R} {b b' : Fin n → R} (ha : a 0 = 1)
    (h : Φ n a b = Φ n a' b') : a = a' ∧ b = b' := by
  have hcol0 : ∀ r : Fin (n+1), a r = a' r := by
    intro r
    have := congrFun (congrFun h r) 0
    simpa [Φ, ext, Fin.is_le] using this
  have haa : a = a' := funext hcol0
  subst haa
  refine ⟨rfl, ?_⟩
  have hcol1 : X^(n+1) ∣ toS a * (X * toS b) - toS a * (X * toS b') := by
    rw [X_pow_dvd_sub_iff]; intro r hr
    have := congrFun (congrFun h ⟨r, hr⟩) ⟨1, by omega⟩
    simpa [Φ] using this
  rw [show toS a * (X * toS b) - toS a * (X * toS b') = X^1 * ((toS b - toS b') * toS a) by ring]
    at hcol1
  have h3 : X^(1+n) ∣ X^1 * ((toS b - toS b') * toS a) := by
    rw [show (1:ℕ) + n = n + 1 by omega]; exact hcol1
  have hu : constantCoeff (toS a) = 1 := by rw [cc_toS, ext_zero, ha]
  have h2 := dvd_of_mul_unit (isUnit_of_cc hu) (X_pow_cancel h3)
  funext i
  have := (X_pow_dvd_sub_iff.mp h2) i i.isLt
  simpa [ext] using this

lemma LΦ_entry (n : ℕ) (a : Fin (n+1) → R) (b : Fin n → R) (r c : Fin (n+1)) :
    (L (n+1) + Φ n a b) r c = coeff (r:ℕ) (X^(c:ℕ) * (ones + toS a * toS b ^ (c:ℕ))) := by
  rw [Matrix.add_apply, mul_add, map_add, coeff_X_pow_mul',
    show X^(c:ℕ) * (toS a * toS b^(c:ℕ)) = toS a * (X * toS b)^(c:ℕ) by ring]
  simp [L, Φ]

theorem char_good (n : ℕ) (hn : 1 ≤ n) (a : Fin (n+1) → R) (b : Fin n → R) (ha : a 0 = 1) :
    IsRiordan (n+1) (L (n+1) + Φ n a b) ↔
    (constantCoeff (toS b) = 1 ∧ (X^n ∣ toS b - 1 ∨ ∃ m < n, X^m ∣ toS b - 1 ∧
      ¬ X^(m+1) ∣ toS b - 1 ∧ ∃ i, i + n ≤ 2*m+1 ∧ coeff i (ones + toS a) ≠ 0)) := by
  have hg : constantCoeff (toS a) = 1 := by rw [cc_toS, ext_zero, ha]
  refine (step1 (n+1) _ (fun c => X^c * (ones + toS a * toS b ^ c))
    (fun r c => LΦ_entry n a b r c)).trans ?_
  refine (step3 n (fun c => ones + toS a * toS b ^ c)).trans ?_
  refine (step4 n hn (toS a) (toS b) hg).trans ?_
  exact and_congr_right fun _ => core n hn _ _

/-- Coefficient form of the condition. -/
def GoodN (n : ℕ) (a : Fin (n+1) → R) (b : Fin n → R) : Prop :=
  ext b 0 = 1 ∧ ((∀ j, 1 ≤ j → j < n → ext b j = 0) ∨
    ∃ m, 1 ≤ m ∧ m < n ∧ (∀ j, 1 ≤ j → j < m → ext b j = 0) ∧ ext b m = 1 ∧
      ∃ i, 1 ≤ i ∧ i + n ≤ 2*m+1 ∧ ext a i = 0)

lemma z2_ne (x : R) : x ≠ 0 ↔ x = 1 := by revert x; decide
lemma z2_add (x : R) : 1 + x ≠ 0 ↔ x = 0 := by revert x; decide

theorem good_iff (n : ℕ) (a : Fin (n+1) → R) (b : Fin n → R) (ha : a 0 = 1) :
    (constantCoeff (toS b) = 1 ∧ (X^n ∣ toS b - 1 ∨ ∃ m < n, X^m ∣ toS b - 1 ∧
      ¬ X^(m+1) ∣ toS b - 1 ∧ ∃ i, i + n ≤ 2*m+1 ∧ coeff i (ones + toS a) ≠ 0)) ↔
    GoodN n a b := by
  have hu : ∀ j, coeff j (toS b - 1) = ext b j - if j = 0 then 1 else 0 := by
    intro j; rw [map_sub, coeff_toS, coeff_one]
  have ha0 : ext a 0 = 1 := by rw [ext_zero, ha]
  have hδ0 : coeff 0 (ones + toS a) = 0 := by
    rw [map_add, coeff_ones, coeff_toS, ha0]; decide
  rw [cc_toS]
  constructor
  · rintro ⟨hb0, h⟩
    refine ⟨hb0, ?_⟩
    rcases h with h | ⟨m, hmn, hdvd, hndvd, i, hi, hδ⟩
    · left; intro j hj1 hjn
      have := (X_pow_dvd_iff.mp h) j hjn
      rw [hu, if_neg (by omega), sub_zero] at this; exact this
    · right
      have hpre : ∀ j < m, coeff j (toS b - 1) = 0 := X_pow_dvd_iff.mp hdvd
      have hm : coeff m (toS b - 1) ≠ 0 := by
        intro h0; apply hndvd; rw [X_pow_dvd_iff]; intro j hj
        rcases Nat.lt_or_ge j m with hj' | hj'
        · exact hpre j hj'
        · rw [show j = m by omega]; exact h0
      have hm1 : 1 ≤ m := by
        by_contra h0
        apply hm; rw [show m = 0 by omega, hu, hb0]; simp
      refine ⟨m, hm1, hmn, fun j hj1 hjm => ?_, ?_, ?_⟩
      · have := hpre j hjm; rw [hu, if_neg (by omega), sub_zero] at this; exact this
      · rw [hu, if_neg (by omega), sub_zero] at hm; exact (z2_ne _).mp hm
      · refine ⟨i, ?_, hi, ?_⟩
        · by_contra h0
          apply hδ; rw [show i = 0 by omega]; exact hδ0
        · rw [map_add, coeff_ones, coeff_toS] at hδ; exact (z2_add _).mp hδ
  · rintro ⟨hb0, h | ⟨m, hm1, hmn, hpre, hm, i, hi1, hi, hai⟩⟩
    · refine ⟨hb0, Or.inl ?_⟩
      rw [X_pow_dvd_iff]; intro j hj; rw [hu]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [hb0]
      · rw [if_neg (by omega), sub_zero]; exact h j hj0 hj
    · refine ⟨hb0, Or.inr ⟨m, hmn, ?_, ?_, i, hi, ?_⟩⟩
      · rw [X_pow_dvd_iff]; intro j hj; rw [hu]
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp [hb0]
        · rw [if_neg (by omega), sub_zero]; exact hpre j hj0 hj
      · intro hd
        have := (X_pow_dvd_iff.mp hd) m (by omega)
        rw [hu, if_neg (by omega), sub_zero, hm] at this; exact one_ne_zero this
      · rw [map_add, coeff_ones, coeff_toS]; exact (z2_add _).mpr hai

/-! ## Counting -/

open Classical

lemma card_fix (k : ℕ) (p : ℕ → Prop) [DecidablePred p] (v : ℕ → R) :
    (univ.filter fun a : Fin k → R => ∀ j, p j → j < k → ext a j = v j).card
      = 2^(k - ((range k).filter p).card) := by
  have h1 : (univ.filter fun a : Fin k → R => ∀ j, p j → j < k → ext a j = v j)
      = Fintype.piFinset (fun i : Fin k => if p i then {v i} else univ) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with hp
      · rw [mem_singleton]; have := h i hp i.isLt; simpa [ext] using this
      · exact mem_univ _
    · intro h j hp hj
      have := h ⟨j, hj⟩
      rw [if_pos hp, mem_singleton] at this
      simp [ext, hj, this]
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ i : Fin k, (if p i then ({v i} : Finset R) else univ).card
      = if p i then 1 else 2 := by
    intro i; split_ifs <;> simp
  simp_rw [h2]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  have h3 : (univ.filter fun i : Fin k => p i).card = ((range k).filter p).card := by
    rw [← card_map Fin.valEmbedding]; congr 1; ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hp, rfl⟩; exact ⟨i.isLt, hp⟩
    · rintro ⟨hx, hp⟩; exact ⟨⟨x, hx⟩, hp, rfl⟩
  have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun i : Fin k => p i)
  simp only [card_univ, Fintype.card_fin] at h4
  omega

lemma card_range_le (k m : ℕ) : ((range k).filter (· ≤ m)).card = min (m+1) k := by
  have : (range k).filter (· ≤ m) = range (min (m+1) k) := by
    ext x; simp only [mem_filter, mem_range, lt_min_iff]; omega
  rw [this, card_range]

lemma card_range_eq0 (k : ℕ) (hk : 1 ≤ k) : ((range k).filter (· = 0)).card = 1 := by
  have : (range k).filter (· = 0) = {0} := by
    ext x; simp only [mem_filter, mem_range, mem_singleton]; omega
  rw [this, card_singleton]

/-- Admissible `g`-vectors for the case "first nonzero coefficient of `u` at `m`". -/
def Aset (n m : ℕ) : Finset (Fin (n+1) → R) :=
  univ.filter fun a => ext a 0 = 1 ∧ (m < n → ∃ i, 1 ≤ i ∧ i + n ≤ 2*m+1 ∧ ext a i = 0)

/-- `b`-vectors with `b₀ = 1` whose first nonzero coefficient after `b₀` is at `m`
(`m = n`: none). -/
def Bset (n m : ℕ) : Finset (Fin n → R) :=
  univ.filter fun b => ∀ j, j ≤ m → j < n → ext b j = if j = 0 ∨ j = m then 1 else 0

def A0 (n : ℕ) : Finset (Fin (n+1) → R) :=
  univ.filter fun a => ∀ j, j = 0 → j < n+1 → ext a j = 1

def A1 (n K : ℕ) : Finset (Fin (n+1) → R) :=
  univ.filter fun a => ∀ j, j ≤ K → j < n+1 → ext a j = 1

lemma card_Bset (n m : ℕ) : (Bset n m).card = 2^(n - min (m+1) n) := by
  have h := card_fix n (· ≤ m) (fun j => if j = 0 ∨ j = m then 1 else 0)
  rw [card_range_le] at h
  rw [← h]; congr 1; ext b; simp [Bset]

lemma card_A0 (n : ℕ) : (A0 n).card = 2^n := by
  have h := card_fix (n+1) (· = 0) (fun _ => 1)
  rw [card_range_eq0 _ (by omega), Nat.add_sub_cancel] at h
  rw [← h]; congr 1

lemma card_A1 (n K : ℕ) (hK : K ≤ n) : (A1 n K).card = 2^(n - K) := by
  have h := card_fix (n+1) (· ≤ K) (fun _ => 1)
  rw [card_range_le, show n + 1 - min (K+1) (n+1) = n - K by omega] at h
  rw [← h]; congr 1; ext b; simp [A1]

lemma card_Aset_top (n : ℕ) : (Aset n n).card = 2^n := by
  have : Aset n n = A0 n := by
    ext a; simp only [Aset, A0, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, -⟩ j rfl _; exact h
    · intro h; exact ⟨h 0 rfl (by omega), fun h' => absurd h' (lt_irrefl n)⟩
  rw [this, card_A0]

lemma card_Aset_lt (n m : ℕ) (hm : m < n) :
    (Aset n m).card = 2^n - 2^(n - (2*m+1-n)) := by
  have hsub : A1 n (2*m+1-n) ⊆ A0 n := by
    intro a; simp only [A0, A1, mem_filter, mem_univ, true_and]
    intro h j hj0 hj; exact h j (by omega) hj
  have heq : Aset n m = A0 n \ A1 n (2*m+1-n) := by
    ext a; simp only [Aset, A0, A1, mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h0, h⟩
      obtain ⟨i, hi1, hi, hai⟩ := h hm
      refine ⟨fun j hj _ => by subst hj; exact h0, fun hall => ?_⟩
      have := hall i (by omega) (by omega)
      rw [hai] at this; exact zero_ne_one this
    · rintro ⟨h0, hn1⟩
      refine ⟨h0 0 rfl (by omega), fun _ => ?_⟩
      by_contra hne
      push Not at hne
      apply hn1; intro j hj hj'
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact h0 0 rfl (by omega)
      · exact (z2_ne _).mp (hne j hj0 (by omega))
  rw [heq, card_sdiff_of_subset hsub, card_A0, card_A1 _ _ (by omega)]

/-- The good parameter pairs `(a, b)` with `a₀ = 1`. -/
def S (n : ℕ) : Finset ((Fin (n+1) → R) × (Fin n → R)) :=
  univ.filter fun p => p.1 0 = 1 ∧ GoodN n p.1 p.2

lemma S_eq (n : ℕ) (hn : 1 ≤ n) :
    S n = (Ico 1 (n+1)).biUnion (fun m => Aset n m ×ˢ Bset n m) := by
  ext p
  rcases p with ⟨a, b⟩
  rw [S, mem_filter, mem_biUnion]
  simp only [GoodN, Aset, Bset, mem_filter, mem_univ, true_and, mem_Ico,
    mem_product, ext_zero]
  constructor
  · rintro ⟨ha, hb0, h | ⟨m, hm1, hmn, hpre, hm, i, hi1, hi, hai⟩⟩
    · refine ⟨n, ⟨hn, by omega⟩, ⟨ha, fun h' => absurd h' (lt_irrefl n)⟩, fun j hj hjn => ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [hb0]
      · rw [if_neg (by omega)]; exact h j hj0 hjn
    · refine ⟨m, ⟨hm1, by omega⟩, ⟨ha, fun _ => ⟨i, hi1, hi, hai⟩⟩, fun j hj hjn => ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [hb0]
      · rcases Nat.lt_or_ge j m with hjm | hjm
        · rw [if_neg (by omega)]; exact hpre j hj0 hjm
        · rw [show j = m by omega, if_pos (Or.inr rfl)]; exact hm
  · rintro ⟨m, ⟨hm1, hmn⟩, ⟨ha, hA⟩, hB⟩
    refine ⟨ha, by simpa using hB 0 (by omega) (by omega), ?_⟩
    rcases Nat.lt_or_ge m n with hlt | hge
    · right
      refine ⟨m, hm1, hlt, fun j hj1 hjm => ?_, ?_, hA hlt⟩
      · have := hB j (by omega) (by omega); rwa [if_neg (by omega)] at this
      · have := hB m le_rfl hlt; rwa [if_pos (Or.inr rfl)] at this
    · left; intro j hj1 hjn
      have := hB j (by omega) hjn; rwa [if_neg (by omega)] at this

lemma disj (n : ℕ) :
    ((Ico 1 (n+1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun m => Aset n m ×ˢ Bset n m) := by
  intro m hm m' hm' hne
  simp only [coe_Ico, Set.mem_Ico] at hm hm'
  rw [Function.onFun, disjoint_product]
  right
  rw [Finset.disjoint_left]
  intro b hb hb'
  simp only [Bset, mem_filter, mem_univ, true_and] at hb hb'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h1 := hb m le_rfl (by omega); have h2 := hb' m (by omega) (by omega)
    rw [if_pos (Or.inr rfl)] at h1; rw [if_neg (by omega)] at h2
    rw [h1] at h2; exact one_ne_zero h2
  · have h1 := hb' m' le_rfl (by omega); have h2 := hb m' (by omega) (by omega)
    rw [if_pos (Or.inr rfl)] at h1; rw [if_neg (by omega)] at h2
    rw [h1] at h2; exact one_ne_zero h2

/-- Half the count, as an explicit sum. -/
def f (n : ℕ) : ℕ := ∑ m ∈ Ico 1 n, (2^n - 2^(n - (2*m+1-n))) * 2^(n-(m+1)) + 2^n

lemma card_S (n : ℕ) (hn : 1 ≤ n) : (S n).card = f n := by
  rw [S_eq n hn, card_biUnion (disj n), sum_Ico_succ_top (by omega : 1 ≤ n), f]
  congr 1
  · apply sum_congr rfl; intro m hm; rw [mem_Ico] at hm
    rw [card_product, card_Aset_lt n m hm.2, card_Bset, show min (m+1) n = m+1 by omega]
  · rw [card_product, card_Aset_top, card_Bset, show min (n+1) n = n by omega]; simp

/-- Number of `N × N` matrices `M` over `ZMod 2` such that `M` and its lower-triangle
complement `L + M` are both Riordan blocks. -/
def count (N : ℕ) : ℕ := (univ.filter fun M : Matrix (Fin N) (Fin N) R =>
  IsRiordan N M ∧ IsRiordan N (L N + M)).card

lemma L_add_L (N : ℕ) (M : Matrix (Fin N) (Fin N) R) : L N + (L N + M) = M := by
  ext r c; simp only [Matrix.add_apply]; rw [← add_assoc]
  have : ∀ x : R, x + x = 0 := by decide
  rw [this, zero_add]

theorem count_eq (n : ℕ) (hn : 1 ≤ n) : count (n+1) = 2 * f n := by
  set T := univ.filter fun M : Matrix (Fin (n+1)) (Fin (n+1)) R =>
    IsRiordan (n+1) M ∧ IsRiordan (n+1) (L (n+1) + M) with hT
  have hsplit := card_filter_add_card_filter_not (s := T) (fun M => M 0 0 = 1)
  have hswap : (T.filter fun M => ¬ M 0 0 = 1).card = (T.filter fun M => M 0 0 = 1).card := by
    apply card_bij' (fun M _ => L (n+1) + M) (fun M _ => L (n+1) + M)
    · intro M hM
      simp only [hT, mem_filter, mem_univ, true_and] at hM ⊢
      refine ⟨⟨hM.1.2, by rw [L_add_L]; exact hM.1.1⟩, ?_⟩
      have h0 : M 0 0 = 0 := by
        have := hM.2; revert this; generalize M 0 0 = x; revert x; decide
      simp [Matrix.add_apply, L, h0]
    · intro M hM
      simp only [hT, mem_filter, mem_univ, true_and] at hM ⊢
      refine ⟨⟨hM.1.2, by rw [L_add_L]; exact hM.1.1⟩, ?_⟩
      simp [Matrix.add_apply, L, hM.2]
    · intro M _; exact L_add_L _ M
    · intro M _; exact L_add_L _ M
  have himg : (T.filter fun M => M 0 0 = 1) = (S n).image (fun p => Φ n p.1 p.2) := by
    ext M
    simp only [hT, S, mem_filter, mem_univ, true_and, mem_image, Prod.exists]
    constructor
    · rintro ⟨⟨hR, hRL⟩, h00⟩
      obtain ⟨a, b, ha, rfl⟩ := riordan_param n M hR h00
      exact ⟨a, b, ⟨ha, (good_iff n a b ha).mp ((char_good n hn a b ha).mp hRL)⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hg⟩, rfl⟩
      refine ⟨⟨Φ_riordan n a b, (char_good n hn a b ha).mpr ((good_iff n a b ha).mpr hg)⟩, ?_⟩
      simp [Φ, ext_zero, ha]
  have hinj : Set.InjOn (fun p : (Fin (n+1) → R) × (Fin n → R) => Φ n p.1 p.2) (S n) := by
    rintro ⟨a, b⟩ hp ⟨a', b'⟩ _ h
    rw [mem_coe] at hp
    simp only [S, mem_filter, mem_univ, true_and] at hp
    obtain ⟨h1, h2⟩ := Φ_inj n hn hp.1 h
    exact Prod.ext h1 h2
  show T.card = _
  rw [← hsplit, hswap, himg, card_image_of_injOn hinj, card_S n hn]
  ring

lemma f_rec (n : ℕ) (hn : 1 ≤ n) : f (n+2) + 2 = 8 * f n := by
  unfold f
  rw [sum_Ico_succ_top (by omega : 1 ≤ n+1), sum_eq_sum_Ico_succ_bot (by omega : 1 < n+1)]
  have hshift : ∑ k ∈ Ico (1+1) (n+1), (2^(n+2) - 2^(n+2 - (2*k+1-(n+2)))) * 2^(n+2-(k+1))
      = 8 * ∑ m ∈ Ico 1 n, (2^n - 2^(n - (2*m+1-n))) * 2^(n-(m+1)) := by
    rw [← sum_Ico_add', mul_sum]
    apply sum_congr rfl
    intro m hm; rw [mem_Ico] at hm
    rw [show 2*(m+1)+1-(n+2) = 2*m+1-n by omega,
        show n+2-(2*m+1-n) = (n-(2*m+1-n)) + 2 by omega,
        show n+2-((m+1)+1) = (n-(m+1)) + 1 by omega, pow_add, pow_add, pow_add, ← Nat.sub_mul]
    ring
  have e1 : (2^(n+2) - 2^(n+2-(2*1+1-(n+2)))) * 2^(n+2-(1+1)) = 0 := by
    rw [show 2*1+1-(n+2) = 0 by omega]; simp
  have e2 : (2^(n+2) - 2^(n+2-(2*(n+1)+1-(n+2)))) * 2^(n+2-(n+1+1)) = 4 * 2^n - 2 := by
    rw [show n+2-(2*(n+1)+1-(n+2)) = 1 by omega, show n+2-(n+1+1) = 0 by omega,
      pow_one, pow_zero, mul_one, show 2^(n+2) = 4 * 2^n by ring]
  rw [e1, e2, hshift, show 2^(n+2) = 4 * 2^n by ring]
  have hx : 1 ≤ 2^n := Nat.one_le_two_pow
  omega

lemma f_one : f 1 = 2 := by simp [f]
lemma f_two : f 2 = 6 := by decide

theorem odd_closed (j : ℕ) : 7 * (2 * f (2*j+1)) = 3 * 8^(j+1) + 4 := by
  induction j with
  | zero => simp [f_one]
  | succ j ih =>
    have h := f_rec (2*j+1) (by omega)
    rw [show 2*(j+1)+1 = 2*j+1+2 by ring, pow_succ]
    omega

theorem even_closed (j : ℕ) (hj : 1 ≤ j) : 7 * (2 * f (2*j)) = 10 * 8^j + 4 := by
  induction j, hj using Nat.le_induction with
  | base => rw [f_two]; norm_num
  | succ j hj ih =>
    have h := f_rec (2*j) (by omega)
    rw [show 2*(j+1) = 2*j+2 by ring, pow_succ]
    omega

lemma riordan_zero (M : Matrix (Fin 0) (Fin 0) R) : IsRiordan 0 M :=
  ⟨0, 0, by simp, fun r => r.elim0⟩

lemma riordan_one (M : Matrix (Fin 1) (Fin 1) R) : IsRiordan 1 M :=
  ⟨C (M 0 0), 0, by simp, fun r c => by fin_cases r; fin_cases c; simp⟩

theorem count_zero : count 0 = 1 := by
  unfold count
  rw [filter_true_of_mem (fun M _ => ⟨riordan_zero M, riordan_zero _⟩), card_univ]
  decide

theorem count_one : count 1 = 2 := by
  unfold count
  rw [filter_true_of_mem (fun M _ => ⟨riordan_one M, riordan_one _⟩), card_univ]
  decide

/-- **A401496, odd indices.** `a(2k+1) = count (2k)` and `7 a(2k+1) = 3·8^k + 4`. -/
theorem A401496_odd (k : ℕ) : 7 * count (2*k) = 3 * 8^k + 4 := by
  rcases k with _ | k
  · simp [count_zero]
  · rw [show 2*(k+1) = (2*k+1)+1 by ring, count_eq _ (by omega)]; exact odd_closed k

/-- **A401496, even indices.** `a(2k) = count (2k-1)` and `7 a(2k) = 10·8^(k-1) + 4`. -/
theorem A401496_even (k : ℕ) (hk : 1 ≤ k) : 7 * count (2*k-1) = 10 * 8^(k-1) + 4 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
  rcases k with _ | k
  · simp [count_one]
  · rw [show 2*(k+1+1)-1 = 2*(k+1)+1 by omega, count_eq _ (by omega),
      show k+1+1-1 = k+1 by omega]
    exact even_closed (k+1) (by omega)


/-! ## Graph form, in the wording of OEIS A401493 / A401496 -/

/-- A401493 (vertices `0..N`): `G` is a Riordan graph if for some `g, f` over GF(2) with
`f(0) = 0`, for all `j < i`, `i ~ j ↔ [t^(i-1)] g f^j = 1`. (OEIS uses vertices `1..N+1`
and `[t^(i-2)] g f^(j-1)`; this is the same after shifting labels by one.) -/
def IsRiordanGraph (N : ℕ) (G : SimpleGraph (Fin (N+1))) : Prop :=
  ∃ g f : PowerSeries R, constantCoeff f = 0 ∧
    ∀ i j : Fin (N+1), j < i → (G.Adj i j ↔ coeff ((i:ℕ) - 1) (g * f ^ (j:ℕ)) = 1)

/-- Strictly lower part of the adjacency matrix, re-indexed as an `N × N` matrix. -/
def toMat (N : ℕ) (G : SimpleGraph (Fin (N+1))) : Matrix (Fin N) (Fin N) R :=
  fun r c => if (c:ℕ) ≤ r ∧ G.Adj r.succ c.castSucc then 1 else 0

def Mn (N : ℕ) (M : Matrix (Fin N) (Fin N) R) (r c : ℕ) : R :=
  if h : r < N ∧ c < N then M ⟨r, h.1⟩ ⟨c, h.2⟩ else 0

def toGraph (N : ℕ) (M : Matrix (Fin N) (Fin N) R) : SimpleGraph (Fin (N+1)) where
  Adj i j := (j < i ∧ Mn N M ((i:ℕ)-1) j = 1) ∨ (i < j ∧ Mn N M ((j:ℕ)-1) i = 1)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

lemma coeff_lower {g f : PowerSeries R} (hf : constantCoeff f = 0) {r c : ℕ} (h : r < c) :
    coeff r (g * f^c) = 0 := by
  have : X^c ∣ g * f^c := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) c) g
  exact X_pow_dvd_iff.mp this r h

lemma ite_z2 (x : R) : (if x = 1 then (1:R) else 0) = x := by revert x; decide

lemma riordanGraph_iff (N : ℕ) (G : SimpleGraph (Fin (N+1))) :
    IsRiordanGraph N G ↔ IsRiordan N (toMat N G) := by
  constructor
  · rintro ⟨g, f, hf, h⟩
    refine ⟨g, f, hf, fun r c => ?_⟩
    by_cases hcr : (c:ℕ) ≤ r
    · have hlt : c.castSucc < r.succ := by
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      have := h r.succ c.castSucc hlt
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel] at this
      simp only [toMat, hcr, true_and]
      rw [← ite_z2 (coeff (r:ℕ) (g * f^(c:ℕ)))]
      exact if_congr this rfl rfl
    · simp only [toMat, hcr, false_and, if_false]
      exact (coeff_lower hf (by omega)).symm
  · rintro ⟨g, f, hf, h⟩
    refine ⟨g, f, hf, fun i j hji => ?_⟩
    obtain ⟨r, rfl⟩ := (Fin.exists_succ_eq (x := i)).mpr
      (by rintro rfl; exact absurd hji (Fin.not_lt_zero _))
    obtain ⟨c, rfl⟩ := (Fin.exists_castSucc_eq (i := j)).mpr (Fin.ne_last_of_lt hji)
    have hcr : (c:ℕ) ≤ r := by
      have := Fin.lt_def.mp hji; rw [Fin.val_castSucc, Fin.val_succ] at this; omega
    have := h r c
    simp only [toMat, hcr, true_and] at this
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel]
    rw [← this]
    split_ifs with hadj <;> simp [hadj]

lemma toMat_compl (N : ℕ) (G : SimpleGraph (Fin (N+1))) : toMat N Gᶜ = L N + toMat N G := by
  ext r c
  simp only [toMat, L, Matrix.add_apply, SimpleGraph.compl_adj]
  by_cases hcr : (c:ℕ) ≤ r
  · have hne : r.succ ≠ c.castSucc := by
      intro he; have := congrArg Fin.val he
      rw [Fin.val_castSucc, Fin.val_succ] at this; omega
    by_cases hadj : G.Adj r.succ c.castSucc <;> simp [hcr, hne, hadj]; decide
  · simp [hcr]

lemma toGraph_toMat (N : ℕ) (G : SimpleGraph (Fin (N+1))) : toGraph N (toMat N G) = G := by
  have key : ∀ a b : Fin (N+1), b < a → (Mn N (toMat N G) ((a:ℕ)-1) b = 1 ↔ G.Adj a b) := by
    intro a b hba
    obtain ⟨r, rfl⟩ := (Fin.exists_succ_eq (x := a)).mpr
      (by rintro rfl; exact absurd hba (Fin.not_lt_zero _))
    obtain ⟨c, rfl⟩ := (Fin.exists_castSucc_eq (i := b)).mpr (Fin.ne_last_of_lt hba)
    have hcr : (c:ℕ) ≤ r := by
      have := Fin.lt_def.mp hba; rw [Fin.val_castSucc, Fin.val_succ] at this; omega
    simp only [Mn, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel, Fin.is_lt, and_self,
      dite_true, Fin.eta, toMat, hcr, true_and]
    split_ifs with h <;> simp [h]
  ext i j
  change (j < i ∧ _) ∨ (i < j ∧ _) ↔ _
  constructor
  · rintro (⟨h, hm⟩ | ⟨h, hm⟩)
    · exact (key i j h).mp hm
    · exact ((key j i h).mp hm).symm
  · intro hadj
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inr ⟨h, (key j i h).mpr hadj.symm⟩
    · subst h; exact absurd hadj G.irrefl
    · exact Or.inl ⟨h, (key i j h).mpr hadj⟩

lemma riordan_lower (N : ℕ) (M : Matrix (Fin N) (Fin N) R) (h : IsRiordan N M)
    (r c : Fin N) (hrc : (r:ℕ) < c) : M r c = 0 := by
  obtain ⟨g, f, hf, hgf⟩ := h
  rw [hgf]; exact coeff_lower hf hrc

lemma toMat_toGraph (N : ℕ) (M : Matrix (Fin N) (Fin N) R)
    (hM : ∀ r c : Fin N, (r:ℕ) < c → M r c = 0) : toMat N (toGraph N M) = M := by
  ext r c
  by_cases hcr : (c:ℕ) ≤ r
  · have hadj : (toGraph N M).Adj r.succ c.castSucc ↔ M r c = 1 := by
      have h1 : c.castSucc < r.succ := by
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      have h2 : ¬ r.succ < c.castSucc := by
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      change (c.castSucc < r.succ ∧ _) ∨ (r.succ < c.castSucc ∧ _) ↔ _
      simp only [h1, h2, true_and, false_and, or_false, Mn, Fin.val_succ, Fin.val_castSucc,
        Nat.add_sub_cancel, Fin.is_lt, and_self, dite_true, Fin.eta]
    simp only [toMat, hcr, true_and]
    rw [← ite_z2 (M r c)]; exact if_congr hadj rfl rfl
  · simp only [toMat, hcr, false_and, if_false]
    exact (hM r c (by omega)).symm

/-- Number of labeled Riordan graphs on `N+1` vertices whose complement (same labels) is also
a Riordan graph: this is `A401496(N+1)`. -/
def graphCount (N : ℕ) : ℕ := (univ.filter fun G : SimpleGraph (Fin (N+1)) =>
  IsRiordanGraph N G ∧ IsRiordanGraph N Gᶜ).card

theorem graphCount_eq (N : ℕ) : graphCount N = count N := by
  unfold graphCount count
  apply card_bij' (fun G _ => toMat N G) (fun M _ => toGraph N M)
  · intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG ⊢
    rw [riordanGraph_iff, riordanGraph_iff, toMat_compl] at hG
    exact hG
  · intro M hM
    simp only [mem_filter, mem_univ, true_and] at hM ⊢
    rw [riordanGraph_iff, riordanGraph_iff, toMat_compl,
      toMat_toGraph N M (riordan_lower N M hM.1)]
    exact hM
  · intro G _; exact toGraph_toMat N G
  · intro M hM
    simp only [mem_filter, mem_univ, true_and] at hM
    exact toMat_toGraph N M (riordan_lower N M hM.1)

/-- **A401496**, `a(2k+1) = (3·8^k + 4)/7` (graphs on `2k+1` vertices). -/
theorem A401496_a_odd (k : ℕ) : 7 * graphCount (2*k) = 3 * 8^k + 4 := by
  rw [graphCount_eq]; exact A401496_odd k

/-- **A401496**, `a(2k) = (10·8^(k-1) + 4)/7` for `k ≥ 1` (graphs on `2k` vertices). -/
theorem A401496_a_even (k : ℕ) (hk : 1 ≤ k) :
    7 * graphCount (2*k-1) = 10 * 8^(k-1) + 4 := by
  rw [graphCount_eq]; exact A401496_even k hk

/-- **A401496**, `a(n) = 8 a(n-2) - 4` for `n ≥ 3` (stated as `a(m+3) + 4 = 8 a(m+1)`). -/
theorem A401496_rec (m : ℕ) : graphCount (m+2) + 4 = 8 * graphCount m := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 := A401496_a_odd (k+1)
    have h2 := A401496_a_odd k
    rw [show 2*(k+1) = k+k+2 by ring, pow_succ] at h1
    rw [show 2*k = k+k by ring] at h2
    omega
  · have h1 := A401496_a_even (k+2) (by omega)
    have h2 := A401496_a_even (k+1) (by omega)
    rw [show 2*(k+2)-1 = 2*k+1+2 by omega, show k+2-1 = k+1 by omega, pow_succ] at h1
    rw [show 2*(k+1)-1 = 2*k+1 by omega, show k+1-1 = k by omega] at h2
    omega


/-- **A401496**, `a(n+1) - a(n) = 2^floor(3(n-1)/2)` for `n ≥ 1`
(stated as `a(N+2) = a(N+1) + 2^⌊3N/2⌋`). -/
theorem A401496_diff (N : ℕ) : graphCount (N+1) = graphCount N + 2^(3*N/2) := by
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 := A401496_a_even (k+1) (by omega)
    have h2 := A401496_a_odd k
    rw [show 2*(k+1)-1 = k+k+1 by omega, show k+1-1 = k by omega] at h1
    rw [show 2*k = k+k by ring] at h2
    rw [show 3*(k+k)/2 = 3*k by omega, pow_mul]
    norm_num
    omega
  · have h1 := A401496_a_odd (k+1)
    have h2 := A401496_a_even (k+1) (by omega)
    rw [show 2*(k+1) = 2*k+1+1 by ring, pow_succ] at h1
    rw [show 2*(k+1)-1 = 2*k+1 by omega, show k+1-1 = k by omega] at h2
    rw [show 3*(2*k+1)/2 = 3*k+1 by omega, pow_succ, pow_mul]
    norm_num
    omega

/-- **A401496**, `a(n) = 1 + Σ_{k=1}^{n-1} 2^floor(3(k-1)/2)` (here `n = m+1`). -/
theorem A401496_sum (m : ℕ) : graphCount m = 1 + ∑ j ∈ range m, 2^(3*j/2) := by
  induction m with
  | zero => rw [graphCount_eq, count_zero]; simp
  | succ m ih => rw [A401496_diff, ih, sum_range_succ, add_assoc]

end

end A401496

