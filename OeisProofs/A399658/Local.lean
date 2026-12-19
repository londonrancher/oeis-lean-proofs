import OeisProofs.A399658.LocalComp

/-!
# A site with four unused exits at the `2 ^ 63`-th return (OEIS A399658)

At the `n`-th return to `0`, a site `x` has been left at most `cap n x` times.
The author's notes on A399658 conjecture that `cap n x - dep t x ≤ 3` at every site and
every return.  Here it is shown that for `n = 2 ^ 63` the site
`x₀ = 7546395302881180205` has `cap n x₀ - dep t x₀ ≥ 4`.
-/

namespace OeisA399658
namespace Local

local notation "n₀" => (9223372036854775808 : ℕ)
local notation "Np" => (18446744073709551617 : ℕ)
local notation "Nm" => (18446744073709551615 : ℕ)
local notation "MM" => (18446744073709551613 : ℕ)
local notation "Q" => (1676976733973595601 : ℕ)

theorem pow_period (m L : ℕ) (h : 2 ^ L ≡ 1 [MOD m]) (j : ℕ) : 2 ^ j ≡ 2 ^ (j % L) [MOD m] := by
  have e : 2 ^ j = (2 ^ L) ^ (j / L) * 2 ^ (j % L) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h2 := (h.pow (j / L)).mul_right (2 ^ (j % L))
  rw [one_pow, one_mul, ← e] at h2
  exact h2

theorem to_nat_modEq (T s j m : ℕ) (a b μ : ℤ) (ha : a = T) (hb : b = s) (hμ : μ = m)
    (h : a ≡ 2 ^ j * b [ZMOD μ]) : T ≡ 2 ^ j * s [MOD m] := by
  subst ha hb hμ
  exact Int.natCast_modEq_iff.1 (by push_cast; exact h)

theorem to_nat_modEq0 (b j m : ℕ) (μ : ℤ) (hμ : μ = m) (h : (b : ℤ) ≡ 2 ^ j [ZMOD μ]) :
    b ≡ 2 ^ j [MOD m] := by
  subst hμ
  exact Int.natCast_modEq_iff.1 (by push_cast; exact h)

/-! ## Levels 0 and 1 are explicit -/

theorem bad0_form (b : ℕ) (hb : Bad n₀ 0 (b : ℤ)) (h2 : b < Np) :
    ∃ i, i < 128 ∧ b = 2 ^ i % Np := by
  obtain ⟨j, hj⟩ := hb
  have h1 : b ≡ 2 ^ j [MOD Np] := to_nat_modEq0 b j Np _ (by omega) hj
  have h3 := h1.trans (pow_period Np 128 per0 j)
  refine ⟨j % 128, Nat.mod_lt _ (by norm_num), ?_⟩
  have h4 : b % Np = 2 ^ (j % 128) % Np := h3
  rw [Nat.mod_eq_of_lt h2] at h4
  exact h4

theorem bad1_form (c : ℕ) (h3 : 3 ≤ c) (hc : c ≤ Nm - 1) (hb : Bad n₀ 1 (c : ℤ)) :
    ∃ i, i < 128 ∧ ∃ j, j < 64 ∧ c = c1 i j := by
  obtain ⟨j, b, hb1, hb2, hb0, hmod⟩ := (bad_succ_iff n₀ 0 c).1 hb
  lift b to ℕ using (by omega)
  obtain ⟨i, hi, hbi⟩ := bad0_form b hb0 (by omega)
  have h1 : c - 1 ≡ 2 ^ j * (b - 1) [MOD Nm] :=
    to_nat_modEq (c - 1) (b - 1) j Nm _ _ _ (by omega) (by omega) (by omega) hmod
  have h4 := h1.trans ((pow_period Nm 64 per1 j).mul_right (b - 1))
  refine ⟨i, hi, j % 64, Nat.mod_lt _ (by norm_num), ?_⟩
  have h5 : (c - 1) % Nm = (2 ^ (j % 64) * (b - 1)) % Nm := h4
  rw [Nat.mod_eq_of_lt (by omega)] at h5
  unfold c1
  rw [← hbi, ← h5]
  omega

/-! ## Soundness of the tests -/

theorem inv_pow (P o T s j : ℕ) (hP : P ∣ MM) (ho : pm 64 2 o P = 1)
    (ho64 : o < 18446744073709551616) (hP1 : 1 < P) (h : T ≡ 2 ^ j * s [MOD MM]) :
    pm 64 s o P = pm 64 T o P := by
  rw [pm_eq64 _ _ _ ho64] at ho ⊢
  rw [pm_eq64 _ _ _ ho64]
  have h1 : T ≡ 2 ^ j * s [MOD P] := Nat.ModEq.of_dvd hP h
  have h2 := h1.pow o
  have e : (2 ^ j * s) ^ o = (2 ^ o) ^ j * s ^ o := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j o]
  have ho' : 2 ^ o ≡ 1 [MOD P] := by
    show 2 ^ o % P = 1 % P
    rw [ho, Nat.mod_eq_of_lt hP1]
  have h3 := (ho'.pow j).mul_right (s ^ o)
  rw [one_pow, one_mul, ← e] at h3
  exact (h2.trans h3).symm

theorem testA_sound (s T j : ℕ) (hA : testA s T = true) : ¬ T ≡ 2 ^ j * s [MOD MM] := by
  intro h
  unfold testA at hA
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hA
  rcases hA with (hA | hA) | hA
  · exact hA (inv_pow _ _ T s j dvd1 ord1 (by norm_num) (by norm_num) h)
  · exact hA (inv_pow _ _ T s j dvd2 ord2 (by norm_num) (by norm_num) h)
  · exact hA (inv_pow _ _ T s j dvd3 ord3 (by norm_num) (by norm_num) h)

theorem comp_pow (P A T s j : ℕ) (hP : P ∣ MM) (hA : pm 64 2 (A * 24) P = 1)
    (hA64 : A * 24 < 18446744073709551616) (hP1 : 1 < P) (h : T ≡ 2 ^ j * s [MOD MM]) :
    pm 64 T A P = pm 64 2 (A * (j % 24)) P * pm 64 s A P % P := by
  have hr : j % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have hlt : A * (j % 24) < 18446744073709551616 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left A hr.le) hA64
  have hA' : A < 18446744073709551616 := by omega
  rw [pm_eq64 _ _ _ hA64] at hA
  rw [pm_eq64 _ _ _ hA', pm_eq64 _ _ _ hlt, pm_eq64 _ _ _ hA', ← Nat.mul_mod]
  have h1 : T ≡ 2 ^ j * s [MOD P] := Nat.ModEq.of_dvd hP h
  have h2 := h1.pow A
  have e : (2 ^ j * s) ^ A = (2 ^ (A * 24)) ^ (j / 24) * (2 ^ (A * (j % 24)) * s ^ A) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
    congr 2
    have := Nat.div_add_mod j 24
    calc j * A = (24 * (j / 24) + j % 24) * A := by rw [this]
      _ = A * 24 * (j / 24) + A * (j % 24) := by ring
  have ho' : 2 ^ (A * 24) ≡ 1 [MOD P] := by
    show 2 ^ (A * 24) % P = 1 % P
    rw [hA, Nat.mod_eq_of_lt hP1]
  have h3 := (ho'.pow (j / 24)).mul_right (2 ^ (A * (j % 24)) * s ^ A)
  rw [one_pow, one_mul, ← e] at h3
  exact h2.trans h3

theorem testB_sound (s T j : ℕ) (hB : testB s T = true) : ¬ T ≡ 2 ^ j * s [MOD MM] := by
  intro h
  unfold testB at hB
  have hr : j % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have h0 := List.all_eq_true.1 hB (j % 24) (List.mem_range.2 hr)
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h0
  rcases h0 with (h0 | h0) | h0
  · exact h0 (comp_pow _ _ T s j dvd1 ordB1 (by norm_num) (by norm_num) h)
  · exact h0 (comp_pow _ _ T s j dvd2 ordB2 (by norm_num) (by norm_num) h)
  · exact h0 (comp_pow _ _ T s j dvd3 ordB3 (by norm_num) (by norm_num) h)

theorem chk_sound (c T j : ℕ) (h3 : 3 ≤ c) (hc : c ≤ Nm - 1) (h : chk c T = true) :
    ¬ T ≡ 2 ^ j * (c - 2) [MOD MM] := by
  unfold chk at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · omega
  · omega
  · exact testA_sound _ _ j h
  · exact testB_sound _ _ j h

theorem chk_all (i j v : ℕ) (hi : i < 128) (hj : j < 64) (hv : v < 10) :
    chk (c1 i j) ((v + 1) * Q + 1) = true := by
  have h := allChk_true
  unfold allChk at h
  have h1 := List.all_eq_true.1 h i (List.mem_range.2 hi)
  have h2 := List.all_eq_true.1 h1 j (List.mem_range.2 hj)
  exact List.all_eq_true.1 h2 v (List.mem_range.2 hv)

/-! ## Levels 2 and 3 -/

theorem not_bad2 (v : ℕ) (hv : v < 10) : ¬ Bad n₀ 2 (((v + 1) * Q + 3 : ℕ) : ℤ) := by
  intro h
  obtain ⟨j, c, hc1, hc2, hc, hmod⟩ := (bad_succ_iff n₀ 1 _).1 h
  lift c to ℕ using (by omega)
  obtain ⟨i, hi, j', hj', hcij⟩ := bad1_form c (by omega) (by omega) hc
  have h1 : (v + 1) * Q + 1 ≡ 2 ^ j * (c - 2) [MOD MM] :=
    to_nat_modEq ((v + 1) * Q + 1) (c - 2) j MM _ _ _ (by push_cast; ring) (by omega)
      (by omega) hmod
  have h2 := chk_all i j' v hi hj' hv
  rw [← hcij] at h2
  exact chk_sound c _ j (by omega) (by omega) h2 h1

theorem not_bad3 : ¬ Bad n₀ 3 ((Q + 3 : ℕ) : ℤ) := by
  intro h
  obtain ⟨j, b, hb1, hb2, hb, hmod⟩ := (bad_succ_iff n₀ 2 _).1 h
  lift b to ℕ using (by omega)
  have h1 : Q ≡ 2 ^ j * (b - 3) [MOD 11 * Q] :=
    to_nat_modEq Q (b - 3) j (11 * Q) _ _ _ (by omega) (by omega) (by omega) hmod
  have h2 : Q ≡ 2 ^ j * (b - 3) [MOD Q] := Nat.ModEq.of_dvd (Dvd.intro_left 11 rfl) h1
  have h3 : Q ∣ 2 ^ j * (b - 3) := by
    apply Nat.dvd_of_mod_eq_zero
    have h4 : Q % Q = (2 ^ j * (b - 3)) % Q := h2
    rw [← h4, Nat.mod_self]
  have h5 : Q ∣ b - 3 := Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right j copQ) h3
  obtain ⟨w, hw⟩ := h5
  have hb' : b = (w - 1 + 1) * Q + 3 := by omega
  have hw1 : w - 1 < 10 := by omega
  rw [hb'] at hb
  exact not_bad2 (w - 1) hw1 hb

/-! ## The site with four unused exits -/

open scoped Classical in
/-- At the `2 ^ 63`-th return, the site `7546395302881180205` still has at least four of its
`1676976733973595604` exits unused. -/
theorem four_unused_exits (t : ℕ) (h : a (2 ^ 63) = some t) :
    (dep t 7546395302881180205 : ℤ) + 4 ≤ cap (2 ^ 63) 7546395302881180205 := by
  have hn : (2 ^ 63 : ℕ) = n₀ := by norm_num
  rw [hn] at h ⊢
  obtain ⟨-, hd, -⟩ := a_spec h
  have hper : (2 : ℤ) ^ 128 ≡ 1 [ZMOD (2 * (n₀ : ℤ) + 1)] := by
    have := Int.natCast_modEq_iff.2 per0
    push_cast at this
    norm_num
  have hb0 : Bad n₀ 0 ((n₀ : ℤ) + 1) := bad_base n₀ 128 (by norm_num) hper
  have key := dep_le_card_bad n₀ t 7546395302881180205 (by omega) hb0
  have hcap : cap n₀ 7546395302881180205 = 1676976733973595604 := by
    unfold cap; norm_num
  have hR : (n₀ : ℤ) + 1 - 7546395302881180205 = ((Q + 3 : ℕ) : ℤ) := by norm_num
  have htn : (1676976733973595604 : ℤ).toNat = 1676976733973595604 := by norm_num
  rw [hcap, hR, htn] at key
  rw [hcap]
  have hsub : ((Finset.range 1676976733973595604).filter
      fun i => Bad n₀ i ((Q + 3 : ℕ) : ℤ)) ⊆ Finset.Ico 4 1676976733973595604 := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_Ico]
    refine ⟨?_, hi.1⟩
    by_contra hlt
    exact not_bad3 (bad_mono n₀ i 3 _ hi.2 (by omega) (by norm_num) (by norm_num))
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  have := key.trans hcard
  omega

/-- The local conjecture "`M_n(x) - u_n(x) ≤ 3` at every vertex and every return" fails. -/
theorem local_conjecture_false :
    ¬ ∀ (n t : ℕ) (x : ℤ), 1 ≤ n → -(n : ℤ) < x → x ≤ n → a n = some t →
      cap n x - (dep t x : ℤ) ≤ 3 := by
  intro H
  obtain ⟨t, ht⟩ := a_isSome (2 ^ 63)
  have h1 := H (2 ^ 63) t 7546395302881180205 (by norm_num) (by norm_num) (by norm_num) ht
  have h2 := four_unused_exits t ht
  omega

end Local
end OeisA399658

#print axioms OeisA399658.Local.four_unused_exits
#print axioms OeisA399658.Local.local_conjecture_false
