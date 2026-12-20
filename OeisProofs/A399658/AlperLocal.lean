import OeisProofs.A399658.AlperComp
import OeisProofs.A399658.Local
import OeisProofs.A399658.Log

/-!
# A smaller failure of the local conjecture: `n = 7949190205` (found by Alper Ferudun)

Alper Ferudun (communicated by the author, Dec 2026) reported that at the `7949190205`-th return the site
`x = 2649730068` keeps exactly four unused exits: with `2 n - 5 = 3 q`, the mirrored
coordinates `q + 3` and `2 q + 3` form a doubling cycle at level 3 that misses level 2.
This file checks his claim in Lean, for that site and for its partner `x = -2649730067`.
-/

namespace OeisA399658
namespace Alper
open Local

local notation "nA" => (7949190205 : ℕ)
local notation "M0" => (15898380411 : ℕ)
local notation "M1" => (15898380409 : ℕ)
local notation "M2" => (15898380407 : ℕ)
local notation "M4" => (15898380403 : ℕ)
local notation "qA" => (5299460135 : ℕ)

/-- Walking back one level: if `x ≡ 2 ^ j y` modulo `m` and `y < m`, then `y` is `x` times a
power of `2⁻¹`, with the exponent reduced modulo a period of `2⁻¹`. -/
theorem back (m inv L x y j : ℕ) (hinv : 2 * inv % m = 1) (hper : inv ^ L % m = 1)
    (hm : 1 < m) (h : x ≡ 2 ^ j * y [MOD m]) (hy : y < m) :
    y = inv ^ (j % L) % m * x % m := by
  have h1 : inv ^ j * x ≡ inv ^ j * (2 ^ j * y) [MOD m] := h.mul_left _
  have h2 : inv ^ j * (2 ^ j * y) = (2 * inv) ^ j * y := by ring
  have h3 : (2 * inv) ^ j ≡ 1 [MOD m] := by
    have : 2 * inv ≡ 1 [MOD m] := by
      show 2 * inv % m = 1 % m
      rw [hinv, Nat.mod_eq_of_lt hm]
    simpa using this.pow j
  have h4 : inv ^ j * x ≡ y [MOD m] := by
    rw [h2] at h1
    exact h1.trans (by simpa using h3.mul_right y)
  have h5 : inv ^ j ≡ inv ^ (j % L) [MOD m] := by
    have e : inv ^ j = (inv ^ L) ^ (j / L) * inv ^ (j % L) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have hL : inv ^ L ≡ 1 [MOD m] := by
      show inv ^ L % m = 1 % m
      rw [hper, Nat.mod_eq_of_lt hm]
    rw [e]
    simpa using (hL.pow (j / L)).mul_right (inv ^ (j % L))
  have h6 : y ≡ inv ^ (j % L) % m * x [MOD m] :=
    h4.symm.trans ((h5.trans (Nat.mod_modEq _ _).symm).mul_right x)
  have h7 : y % m = inv ^ (j % L) % m * x % m := h6
  rwa [Nat.mod_eq_of_lt hy] at h7

/-! ## Level 0: the tests are sound -/

theorem LA_ok' (p : ℕ × ℕ) (hp : p ∈ LA) : p.1 ∣ M0 ∧ 1 < p.1 ∧ 2 ^ p.2 % p.1 = 1 := by
  have h := List.all_eq_true.1 LA_ok p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨Nat.dvd_of_mod_eq_zero h.1.1, h.1.2, h.2⟩

theorem LB_ok' (p : ℕ × ℕ) (hp : p ∈ LB) : p.1 ∣ M0 ∧ 1 < p.1 ∧ 2 ^ (p.2 * 70) % p.1 = 1 := by
  have h := List.all_eq_true.1 LB_ok p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨Nat.dvd_of_mod_eq_zero h.1.1, h.1.2, h.2⟩

theorem tA_sound (b e : ℕ) (hA : tA b = true) : ¬ b ≡ 2 ^ e [MOD M0] := by
  intro h
  unfold tA at hA
  obtain ⟨p, hp, hne⟩ := List.any_eq_true.1 hA
  obtain ⟨hd, h1, ho⟩ := LA_ok' p hp
  simp only [bne_iff_ne, ne_eq] at hne
  apply hne
  have h2 : b ^ p.2 ≡ 1 [MOD p.1] := by
    have h3 := (Nat.ModEq.of_dvd hd h).pow p.2
    have ho' : 2 ^ p.2 ≡ 1 [MOD p.1] := by
      show 2 ^ p.2 % p.1 = 1 % p.1
      rw [ho, Nat.mod_eq_of_lt h1]
    have ee : (2 ^ e) ^ p.2 = (2 ^ p.2) ^ e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [ee] at h3
    simpa using h3.trans (ho'.pow e)
  rw [← Nat.pow_mod]
  have h4 : b ^ p.2 % p.1 = 1 % p.1 := h2
  rw [h4, Nat.mod_eq_of_lt h1]

theorem tB_sound (b e : ℕ) (hB : tB b = true) : ¬ b ≡ 2 ^ e [MOD M0] := by
  intro h
  unfold tB at hB
  have hr : e % 70 < 70 := Nat.mod_lt _ (by norm_num)
  have h0 := List.all_eq_true.1 hB (e % 70) (List.mem_range.2 hr)
  obtain ⟨p, hp, hne⟩ := List.any_eq_true.1 h0
  obtain ⟨hd, h1, ho⟩ := LB_ok' p hp
  simp only [bne_iff_ne, ne_eq] at hne
  apply hne
  rw [← Nat.pow_mod]
  have h3 := (Nat.ModEq.of_dvd hd h).pow p.2
  have ho' : 2 ^ (p.2 * 70) ≡ 1 [MOD p.1] := by
    show 2 ^ (p.2 * 70) % p.1 = 1 % p.1
    rw [ho, Nat.mod_eq_of_lt h1]
  have e1 : (2 ^ e) ^ p.2 = (2 ^ (p.2 * 70)) ^ (e / 70) * 2 ^ (p.2 * (e % 70)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have := Nat.div_add_mod e 70
    calc e * p.2 = (70 * (e / 70) + e % 70) * p.2 := by rw [this]
      _ = p.2 * 70 * (e / 70) + p.2 * (e % 70) := by ring
  rw [e1] at h3
  have h5 := h3.trans (by simpa using (ho'.pow (e / 70)).mul_right (2 ^ (p.2 * (e % 70))))
  exact h5

theorem chk0_sound (b e : ℕ) (h2 : 2 ≤ b) (hb : b ≤ 2 * nA - 1) (h : chk0 b = true) :
    ¬ b ≡ 2 ^ e [MOD M0] := by
  unfold chk0 at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · omega
  · omega
  · exact tA_sound b e h
  · exact tB_sound b e h

/-! ## Level 1 -/

theorem not_bad1 (c : ℕ) (h3 : 3 ≤ c) (hc : c ≤ 2 * nA - 2) (hl : lev1 c = true) :
    ¬ Bad nA 1 (c : ℤ) := by
  intro hb
  obtain ⟨j, b, hb1, hb2, hb0, hmod⟩ := (bad_succ_iff nA 0 c).1 hb
  lift b to ℕ using (by omega)
  have h1 : c - 1 ≡ 2 ^ j * (b - 1) [MOD M1] :=
    to_nat_modEq (c - 1) (b - 1) j M1 _ _ _ (by omega) (by omega) (by omega) hmod
  have h2 := back M1 _ 180 _ _ j inv1_ok per1 (by norm_num) h1 (by omega)
  have h4 := List.all_eq_true.1 hl (j % 180) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rw [← h2, show 1 + (b - 1) = b by omega] at h4
  obtain ⟨e, he⟩ := (bad_zero_iff nA b).1 hb0
  exact chk0_sound b e (by omega) (by omega) h4 (to_nat_modEq0 b e M0 _ (by omega) he)

/-! ## Level 2 -/

theorem not_bad2_gen (t : ℕ) (_ht : 1 ≤ t) (_ht2 : t + 2 ≤ 2 * nA - 2)
    (hall : ∀ j, j < 2100 → lev2b t j = true) : ¬ Bad nA 2 ((t + 2 : ℕ) : ℤ) := by
  intro hb
  obtain ⟨j, c, hc1, hc2, hc, hmod⟩ := (bad_succ_iff nA 1 _).1 hb
  lift c to ℕ using (by omega)
  have h1 : t ≡ 2 ^ j * (c - 2) [MOD M2] :=
    to_nat_modEq t (c - 2) j M2 _ _ _ (by push_cast; ring) (by omega) (by omega) hmod
  have h2 := back M2 _ 2100 _ _ j inv2_ok per2 (by norm_num) h1 (by omega)
  have h4 := hall (j % 2100) (Nat.mod_lt _ (by norm_num))
  unfold lev2b at h4
  rw [← h2, show 2 + (c - 2) = c by omega] at h4
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h4
  rcases h4 with (h4 | h4) | h4
  · omega
  · omega
  · exact not_bad1 c (by omega) (by omega) h4 hc

theorem lev2b_of_chunk (t k j : ℕ) (h : lev2 t (50 * k) (50 * k + 50) = true)
    (hj1 : 50 * k ≤ j) (hj2 : j < 50 * k + 50) : lev2b t j = true := by
  unfold lev2 at h
  exact List.all_eq_true.1 h j (List.mem_range'_1.2 ⟨hj1, by omega⟩)

theorem all1 : ∀ j, j < 2100 → lev2b 5299460136 j = true := by
  intro j hj
  have hk : j / 50 < 42 := by omega
  apply lev2b_of_chunk _ (j / 50) j _ (by omega) (by omega)
  generalize j / 50 = k at hk
  interval_cases k <;> simp only [Nat.reduceMul, Nat.reduceAdd]
  · exact ck1_0
  · exact ck1_1
  · exact ck1_2
  · exact ck1_3
  · exact ck1_4
  · exact ck1_5
  · exact ck1_6
  · exact ck1_7
  · exact ck1_8
  · exact ck1_9
  · exact ck1_10
  · exact ck1_11
  · exact ck1_12
  · exact ck1_13
  · exact ck1_14
  · exact ck1_15
  · exact ck1_16
  · exact ck1_17
  · exact ck1_18
  · exact ck1_19
  · exact ck1_20
  · exact ck1_21
  · exact ck1_22
  · exact ck1_23
  · exact ck1_24
  · exact ck1_25
  · exact ck1_26
  · exact ck1_27
  · exact ck1_28
  · exact ck1_29
  · exact ck1_30
  · exact ck1_31
  · exact ck1_32
  · exact ck1_33
  · exact ck1_34
  · exact ck1_35
  · exact ck1_36
  · exact ck1_37
  · exact ck1_38
  · exact ck1_39
  · exact ck1_40
  · exact ck1_41

theorem all2 : ∀ j, j < 2100 → lev2b 10598920271 j = true := by
  intro j hj
  have hk : j / 50 < 42 := by omega
  apply lev2b_of_chunk _ (j / 50) j _ (by omega) (by omega)
  generalize j / 50 = k at hk
  interval_cases k <;> simp only [Nat.reduceMul, Nat.reduceAdd]
  · exact ck2_0
  · exact ck2_1
  · exact ck2_2
  · exact ck2_3
  · exact ck2_4
  · exact ck2_5
  · exact ck2_6
  · exact ck2_7
  · exact ck2_8
  · exact ck2_9
  · exact ck2_10
  · exact ck2_11
  · exact ck2_12
  · exact ck2_13
  · exact ck2_14
  · exact ck2_15
  · exact ck2_16
  · exact ck2_17
  · exact ck2_18
  · exact ck2_19
  · exact ck2_20
  · exact ck2_21
  · exact ck2_22
  · exact ck2_23
  · exact ck2_24
  · exact ck2_25
  · exact ck2_26
  · exact ck2_27
  · exact ck2_28
  · exact ck2_29
  · exact ck2_30
  · exact ck2_31
  · exact ck2_32
  · exact ck2_33
  · exact ck2_34
  · exact ck2_35
  · exact ck2_36
  · exact ck2_37
  · exact ck2_38
  · exact ck2_39
  · exact ck2_40
  · exact ck2_41

/-! ## Level 3: the cycle `{q + 3, 2 q + 3}` modulo `2 n - 5 = 3 q` -/

theorem copQ : Nat.Coprime qA 2 := by decide +kernel

theorem not_bad3 (v : ℕ) (_hv1 : 1 ≤ v) (_hv2 : v ≤ 2) : ¬ Bad nA 3 ((v * qA + 3 : ℕ) : ℤ) := by
  intro h
  obtain ⟨j, b, hb1, hb2, hb, hmod⟩ := (bad_succ_iff nA 2 _).1 h
  lift b to ℕ using (by omega)
  have h1 : v * qA ≡ 2 ^ j * (b - 3) [MOD 3 * qA] :=
    to_nat_modEq (v * qA) (b - 3) j (3 * qA) _ _ _ (by push_cast; ring) (by omega) (by omega)
      hmod
  have h2 : v * qA ≡ 2 ^ j * (b - 3) [MOD qA] := Nat.ModEq.of_dvd (Dvd.intro_left 3 rfl) h1
  have h3 : qA ∣ 2 ^ j * (b - 3) := by
    apply Nat.dvd_of_mod_eq_zero
    have h4 : (v * qA) % qA = (2 ^ j * (b - 3)) % qA := h2
    rw [← h4, Nat.mul_mod_left]
  have h5 : qA ∣ b - 3 := Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right j copQ) h3
  obtain ⟨w, hw⟩ := h5
  have hw1 : w = 1 ∨ w = 2 := by omega
  rcases hw1 with rfl | rfl
  · have hb' : b = 5299460136 + 2 := by omega
    rw [hb'] at hb
    exact not_bad2_gen _ (by norm_num) (by norm_num) all1 hb
  · have hb' : b = 10598920271 + 2 := by omega
    rw [hb'] at hb
    exact not_bad2_gen _ (by norm_num) (by norm_num) all2 hb

/-! ## Level 4: both sites are bad there -/

theorem bad4_of (R J : ℕ) (hR1 : 5 ≤ R) (hR2 : R ≤ 2 * nA - 4) (hJ : J < 18446744073709551616)
    (hcomp : pm 64 2 J M4 * (nA - 3) % M4 = R - 4) : Bad nA 4 (R : ℤ) := by
  refine (bad_succ_iff nA 3 _).2 ⟨J, (nA : ℤ) + 1, by norm_num, by norm_num,
    bad_mid nA 3 (by norm_num), ?_⟩
  rw [pm_eq64 _ _ _ hJ] at hcomp
  have h1 : R - 4 ≡ 2 ^ J * (nA - 3) [MOD M4] := by
    show (R - 4) % M4 = (2 ^ J * (nA - 3)) % M4
    rw [← Nat.mod_mul_mod, hcomp, Nat.mod_eq_of_lt (by omega)]
  have h2 := Int.natCast_modEq_iff.2 h1
  convert h2 using 1 <;> (try rw [Nat.cast_sub (by omega)]) <;> push_cast <;> ring

/-! ## The two sites with exactly four unused exits -/

theorem comp1 : pm 64 2 13137831895 M4 * (nA - 3) % M4 = 5299460138 - 4 := by decide +kernel
theorem comp2 : pm 64 2 5188641694 M4 * (nA - 3) % M4 = 10598920273 - 4 := by decide +kernel

/-- **Ferudun's example.** At the `7949190205`-th return, the site `2649730068` (mirrored
coordinate `q + 3`, `q = (2 n - 5) / 3`) has exactly four unused exits. -/
theorem exactly_four_unused (t : ℕ) (h : a 7949190205 = some t) :
    (dep t 2649730068 : ℤ) + 4 = cap 7949190205 2649730068 := by
  have hcap : cap nA 2649730068 = 5299460138 := by unfold cap; norm_num
  have hR : (nA : ℤ) + 1 - 2649730068 = ((1 * qA + 3 : ℕ) : ℤ) := by norm_num
  have h3 := used_iff_bad (by norm_num) h 2649730068 3 (by rw [hcap]; norm_num)
  have h4 := used_iff_bad (by norm_num) h 2649730068 4 (by rw [hcap]; norm_num)
  rw [hR] at h3 h4
  have nb := not_bad3 1 le_rfl (by norm_num)
  have b4 : Bad nA 4 ((1 * qA + 3 : ℕ) : ℤ) :=
    bad4_of _ 13137831895 (by norm_num) (by norm_num) (by norm_num) comp1
  have x3 := mt h3.1 nb
  have x4 := h4.2 b4
  rw [hcap] at x3 x4 ⊢
  push_cast at x3 x4
  omega

/-- The partner site `-2649730067` (mirrored coordinate `2 q + 3`) also has exactly four
unused exits at the `7949190205`-th return. -/
theorem exactly_four_unused' (t : ℕ) (h : a 7949190205 = some t) :
    (dep t (-2649730067) : ℤ) + 4 = cap 7949190205 (-2649730067) := by
  have hcap : cap nA (-2649730067) = 5299460138 := by unfold cap; norm_num
  have hR : (nA : ℤ) + 1 - (-2649730067) = ((2 * qA + 3 : ℕ) : ℤ) := by norm_num
  have h3 := used_iff_bad (by norm_num) h (-2649730067) 3 (by rw [hcap]; norm_num)
  have h4 := used_iff_bad (by norm_num) h (-2649730067) 4 (by rw [hcap]; norm_num)
  rw [hR] at h3 h4
  have nb := not_bad3 2 (by norm_num) le_rfl
  have b4 : Bad nA 4 ((2 * qA + 3 : ℕ) : ℤ) :=
    bad4_of _ 5188641694 (by norm_num) (by norm_num) (by norm_num) comp2
  have x3 := mt h3.1 nb
  have x4 := h4.2 b4
  rw [hcap] at x3 x4 ⊢
  push_cast at x3 x4
  omega

/-- The local conjecture "`M_n(x) - u_n(x) ≤ 3` at every vertex and every return" already
fails at `n = 7949190205` (Ferudun's example; the earlier Lean counterexample was `n = 2 ^ 63`). -/
theorem local_conjecture_false_small :
    ∃ t : ℕ, a 7949190205 = some t ∧ cap 7949190205 2649730068 - (dep t 2649730068 : ℤ) = 4 ∧
      cap 7949190205 (-2649730067) - (dep t (-2649730067) : ℤ) = 4 := by
  obtain ⟨t, ht⟩ := a_isSome 7949190205
  have h1 := exactly_four_unused t ht
  have h2 := exactly_four_unused' t ht
  exact ⟨t, ht, by omega, by omega⟩

end Alper
end OeisA399658

#print axioms OeisA399658.Alper.exactly_four_unused
#print axioms OeisA399658.Alper.exactly_four_unused'
#print axioms OeisA399658.Alper.local_conjecture_false_small
