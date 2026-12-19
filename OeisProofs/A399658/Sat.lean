import OeisProofs.A399658.Caps

namespace OeisA399658

/-- At a time when the walk sits at `0`, arrivals and departures agree at every site. -/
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

/-- Propagation of saturation along the jump that uses the last exit. -/
theorem sat_step {n T : ℕ} (hT : pos T = 0) (hd : dep T 0 = n) (u : ℤ)
    (h1 : (dep T u : ℤ) = cap n u) (h2 : 1 ≤ cap n u) :
    ∃ y : ℤ, (dep T y : ℤ) = cap n y ∧ 1 ≤ cap n y ∧
      ((2 * n + 1 : ℤ) ∣ 2 * (n + 1 - y) - (n + 1 - u)) := by
  have hW : Within n T := within_of_dep_zero n T (by omega)
  have heq : (arr T u : ℤ) = cap n u := by
    rw [arr_eq_dep_of_pos_zero hT]; exact h1
  obtain ⟨s, hs, hpu, hri⟩ := arr_surj n T u hW heq 0 le_rfl (by omega)
  have hsucc := dep_succ s (pos s)
  simp only [↓reduceIte] at hsucc
  have hmono := dep_mono (show s + 1 ≤ T by omega) (pos s)
  have hle := dep_le_cap n T (pos s) (by omega)
  have hpr := pos_succ_ri n s
  rw [hri, hpu] at hpr
  unfold ri at hri
  have hc1 : 1 ≤ cap n (pos s) := by omega
  have hc2 : (dep T (pos s) : ℤ) = cap n (pos s) := by omega
  refine ⟨pos s, hc2, hc1, ?_⟩
  by_cases hy : 0 < pos s
  · simp only [hy, ↓reduceIte] at hpr
    exact ⟨0, by rw [hpr]; ring⟩
  · simp only [hy, ↓reduceIte] at hpr
    exact ⟨1, by rw [hpr]; ring⟩

/-- Iterating `sat_step` from the origin. -/
theorem sat_iter {n T : ℕ} (hn : 1 ≤ n) (hT : pos T = 0) (hd : dep T 0 = n) (k : ℕ) :
    ∃ y : ℤ, (dep T y : ℤ) = cap n y ∧ 1 ≤ cap n y ∧
      ((2 * n + 1 : ℤ) ∣ 2 ^ k * (n + 1 - y) - (n + 1)) := by
  induction k with
  | zero =>
    refine ⟨0, ?_, ?_, ?_⟩
    · simp [cap, hd]
    · simp only [cap]; norm_num; omega
    · simp
  | succ k ih =>
    obtain ⟨u, h1, h2, h3⟩ := ih
    obtain ⟨y, h4, h5, h6⟩ := sat_step hT hd u h1 h2
    refine ⟨y, h4, h5, ?_⟩
    have e : (2 : ℤ) ^ (k + 1) * (n + 1 - y) - (n + 1)
        = 2 ^ k * (2 * (n + 1 - y) - (n + 1 - u)) + (2 ^ k * (n + 1 - u) - (n + 1)) := by
      ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left h6 _) h3

/-- Some power of two with exponent `≥ i + 1` is `1` modulo `2 n + 1`. -/
theorem exists_pow_two (n i : ℕ) :
    ∃ k : ℕ, ((2 * n + 1 : ℤ) ∣ 2 ^ (k + 1 + i) - 1) := by
  have hcop : Nat.Coprime 2 (2 * n + 1) := by
    rw [Nat.coprime_comm]; simp
  have h := Nat.ModEq.pow_totient hcop
  have hpos : 0 < Nat.totient (2 * n + 1) := Nat.totient_pos.mpr (by omega)
  have h2 : (2 ^ Nat.totient (2 * n + 1)) ^ (i + 1) ≡ 1 [MOD 2 * n + 1] := by
    simpa using h.pow (i + 1)
  rw [← pow_mul] at h2
  have hge : i + 1 ≤ Nat.totient (2 * n + 1) * (i + 1) := Nat.le_mul_of_pos_left _ hpos
  obtain ⟨k, hk⟩ : ∃ k, Nat.totient (2 * n + 1) * (i + 1) = k + 1 + i := ⟨Nat.totient (2 * n + 1) * (i + 1) - (i + 1), by omega⟩
  rw [hk] at h2
  refine ⟨k, ?_⟩
  have h3 := (Int.natCast_modEq_iff.mpr h2).symm.dvd
  push_cast at h3
  exact h3

/-- At the `n`-th return, the site whose mirrored coordinate `n + 1 - x` is a power of two
has used every one of its allowed exits. -/
theorem sat_pow {n T : ℕ} (hn : 1 ≤ n) (hT : pos T = 0) (hd : dep T 0 = n) (i : ℕ)
    (hi : 2 ^ i ≤ 2 * n) :
    (dep T ((n : ℤ) + 1 - 2 ^ i) : ℤ) = cap n ((n : ℤ) + 1 - 2 ^ i) := by
  obtain ⟨k, hk⟩ := exists_pow_two n i
  obtain ⟨y, hy1, hy2, hy3⟩ := sat_iter hn hT hd k
  have hi' : (2 : ℤ) ^ i ≤ 2 * n := by exact_mod_cast hi
  have hi0 : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hdvd : (2 * n + 1 : ℤ) ∣ 2 ^ (k + 1) * ((n + 1 - y) - 2 ^ i) := by
    have e : (2 : ℤ) ^ (k + 1) * ((n + 1 - y) - 2 ^ i)
        = 2 * (2 ^ k * (n + 1 - y) - (n + 1)) + (2 * n + 1) - (2 ^ (k + 1 + i) - 1) := by
      ring
    rw [e]
    exact dvd_sub (dvd_add (Dvd.dvd.mul_left hy3 _) dvd_rfl) hk
  have hcop : IsCoprime (2 * n + 1 : ℤ) ((2 : ℤ) ^ (k + 1)) := by
    apply IsCoprime.pow_right
    exact ⟨1, -n, by ring⟩
  have hdvd2 : (2 * n + 1 : ℤ) ∣ (n + 1 - y) - 2 ^ i := hcop.dvd_of_dvd_mul_left hdvd
  have hrange : 1 ≤ (n : ℤ) + 1 - y ∧ (n : ℤ) + 1 - y ≤ 2 * n := by
    unfold cap at hy2
    split_ifs at hy2 <;> omega
  have hzero : (n : ℤ) + 1 - y - 2 ^ i = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hdvd2
    rw [abs_lt]
    constructor <;> omega
  have hyx : y = (n : ℤ) + 1 - 2 ^ i := by omega
  rw [← hyx]
  exact hy1

theorem dep_pos_ge {n T : ℕ} (h : a n = some T) (x i : ℕ) (hx : 1 ≤ x)
    (hi : x + 2 ^ i ≤ n + 1) : 2 ^ i ≤ dep T (x : ℤ) := by
  have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  obtain ⟨n', hn'⟩ : ∃ n', n' + 1 = x + 2 ^ i := ⟨x + 2 ^ i - 1, by omega⟩
  obtain ⟨T', hT'⟩ := a_isSome n'
  obtain ⟨hpos, hdep, -⟩ := a_spec hT'
  have hs := sat_pow (n := n') (T := T') (by omega) hpos hdep i (by omega)
  have hc : (n' : ℤ) + 1 = x + 2 ^ i := by exact_mod_cast hn'
  have hsite : (n' : ℤ) + 1 - 2 ^ i = x := by omega
  rw [hsite] at hs
  have hxp : (0 : ℤ) < x := by exact_mod_cast hx
  simp only [cap, hxp, ↓reduceIte] at hs
  have hs' : (dep T' (x : ℤ) : ℤ) = ((2 ^ i : ℕ) : ℤ) := by push_cast; omega
  have hs'' : dep T' (x : ℤ) = 2 ^ i := by exact_mod_cast hs'
  have hle := a_mono h hT' (show n' ≤ n by omega)
  have := dep_mono hle (x : ℤ)
  omega

theorem dep_neg_ge {n T : ℕ} (h : a n = some T) (z i : ℕ) (h1 : 2 * z + 2 ≤ 2 ^ i)
    (h2 : 2 ^ i ≤ n + 1 + z) : 2 ^ i ≤ dep T (-(z : ℤ)) + 1 + 2 * z := by
  obtain ⟨n', hn'⟩ : ∃ n', n' + 1 + z = 2 ^ i := ⟨2 ^ i - 1 - z, by omega⟩
  obtain ⟨T', hT'⟩ := a_isSome n'
  obtain ⟨hpos, hdep, -⟩ := a_spec hT'
  have hs := sat_pow (n := n') (T := T') (by omega) hpos hdep i (by omega)
  have hc : (n' : ℤ) + 1 + z = 2 ^ i := by exact_mod_cast hn'
  have hsite : (n' : ℤ) + 1 - 2 ^ i = -(z : ℤ) := by omega
  rw [hsite] at hs
  have hzn : ¬ (0 : ℤ) < -(z : ℤ) := by omega
  simp only [cap, hzn, ↓reduceIte] at hs
  have hs' : ((dep T' (-(z : ℤ)) + 1 + 2 * z : ℕ) : ℤ) = ((2 ^ i : ℕ) : ℤ) := by
    push_cast; omega
  have hs'' : dep T' (-(z : ℤ)) + 1 + 2 * z = 2 ^ i := by exact_mod_cast hs'
  have hle := a_mono h hT' (show n' ≤ n by omega)
  have := dep_mono hle (-(z : ℤ))
  omega

end OeisA399658
