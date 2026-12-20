import OeisProofs.A399658.Zeros

/-!
# Ferudun's sharpened per-site bound for A399658

Statement and paper proof due to Alper Ferudun (revised proofs file, section
"A LOGARITHMIC LOWER BOUND"); machine-checked here.

For `n ≥ 2`, at the `n`-th return every site has at most `⌊log₂ (n - 1)⌋` unused exits
(`site_deficit_log_pred`).  If a site has `D ≥ 1` unused exits, its exit with reverse index
`i = D - 1` is unused, so its mirrored coordinate `R = r + i` is good at level `i`
(`used_iff_bad`).  Good coordinates are closed under doubling `r ↦ 2 r - m_i`
(`m_i = 2 n + 1 - 2 i`, `bad_half`), which decreases `r` while `r > n - i`, so some good `r`
lies in `[1, n - i]` (`good_low`).  Ferudun's zeros lemma (`zeros_of_good`) gives
`i + 1 ≤ nz (r - 1)`, and `nz s ≤ log₂ s` for `s ≥ 1` (`nz_le_log`), so
`D ≤ log₂ (n - D) ≤ log₂ (n - 1)` (`site_deficit_log_sharp`).
-/

namespace OeisA399658

/-- The number of binary zeros of `s ≥ 1` is at most `⌊log₂ s⌋`. -/
theorem nz_le_log : ∀ s : ℕ, 1 ≤ s → nz s ≤ Nat.log 2 s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    rcases Nat.even_or_odd' s with ⟨t, rfl | rfl⟩
    · have ht : 1 ≤ t := by omega
      rw [nz_even t (by omega), show 2 * t = t * 2 by ring,
        Nat.log_mul_base (by norm_num) (by omega)]
      have := ih t (by omega) ht
      omega
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · simpa using (nz_odd 0).trans nz_zero
      · rw [nz_odd]
        exact le_trans (ih t (by omega) ht) (Nat.log_mono_right (by omega))

/-- A coordinate that is good at level `i` has a good coordinate `r` with `1 ≤ r ≤ n - i`
on its doubling orbit modulo `2 n + 1 - 2 i`. -/
theorem good_low (n i : ℕ) (hi : i < n) : ∀ r : ℕ, 1 ≤ r → r + 2 * i ≤ 2 * n →
    ¬ Bad n i ((r : ℤ) + i) → ∃ r0 : ℕ, 1 ≤ r0 ∧ r0 + i ≤ n ∧ ¬ Bad n i ((r0 : ℤ) + i) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro h1 h2 hg
    by_cases hr : r + i ≤ n
    · exact ⟨r, h1, hr, hg⟩
    · -- `r' = 2 r - (2 n + 1 - 2 i)` is the doubling of `r`, and `1 ≤ r' < r`
      obtain ⟨r', hr'⟩ : ∃ r' : ℕ, r' + (2 * n + 1) = 2 * r + 2 * i := ⟨2 * r + 2 * i - (2 * n + 1), by omega⟩
      refine ih r' (by omega) (by omega) (by omega) (fun hb => hg ?_)
      refine bad_half n i hi.le _ _ ?_ hb
      rw [Int.modEq_iff_dvd]
      refine ⟨1, ?_⟩
      have : (r' : ℤ) + (2 * n + 1) = 2 * r + 2 * i := by exact_mod_cast hr'
      linarith

/-- **Sharp per-site bound** (Ferudun).  If a site has `D ≥ 1` unused exits at the `n`-th
return, then `D ≤ ⌊log₂ (n - D)⌋`. -/
theorem site_deficit_log_sharp (n T : ℕ) (hn : 1 ≤ n) (h : a n = some T) (x : ℤ)
    (hD : 1 ≤ cap n x - (dep T x : ℤ)) :
    cap n x - (dep T x : ℤ) ≤ (Nat.log 2 (n - (cap n x - (dep T x : ℤ)).toNat) : ℤ) := by
  set D := cap n x - (dep T x : ℤ) with hDdef
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = D - 1 := ⟨(D - 1).toNat, by omega⟩
  have hdep : (0 : ℤ) ≤ dep T x := Int.natCast_nonneg _
  have hic : (i : ℤ) < cap n x := by omega
  have hcapn : cap n x ≤ n := by unfold cap; split_ifs <;> omega
  have hin : i < n := by omega
  -- the exit with reverse index `i` is unused, so `R = n + 1 - x` is good at level `i`
  have hgood : ¬ Bad n i ((n : ℤ) + 1 - x) := by
    intro hb
    have := (used_iff_bad hn h x i hic).2 hb
    omega
  obtain ⟨-, hr1, hr2⟩ := site_range x i hic
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = (n : ℤ) + 1 - x - i := ⟨((n : ℤ) + 1 - x - i).toNat, by omega⟩
  have hg' : ¬ Bad n i ((r : ℤ) + i) := by
    rwa [show (r : ℤ) + i = (n : ℤ) + 1 - x by omega]
  obtain ⟨r0, h01, h02, h03⟩ := good_low n i hin r (by omega) (by omega) hg'
  have hz := zeros_of_good n (r0 + i) r0 i le_rfl h01 (by omega) hin h03
  have hr0 : 1 ≤ r0 - 1 := by
    by_contra hc
    have e : r0 - 1 = 0 := by omega
    rw [e, nz_zero] at hz
    omega
  have hl := nz_le_log (r0 - 1) hr0
  have hmono : Nat.log 2 (r0 - 1) ≤ Nat.log 2 (n - D.toNat) :=
    Nat.log_mono_right (by omega)
  have : ((i + 1 : ℕ) : ℤ) ≤ (Nat.log 2 (n - D.toNat) : ℤ) := by exact_mod_cast (by omega : i + 1 ≤ Nat.log 2 (n - D.toNat))
  push_cast at this
  omega

/-- Per-site bound for `n ≥ 1`: at most `⌊log₂ (n - 1)⌋` unused exits. -/
theorem site_deficit_log_pred' (n T : ℕ) (hn : 1 ≤ n) (h : a n = some T) (x : ℤ) :
    cap n x - (dep T x : ℤ) ≤ (Nat.log 2 (n - 1) : ℤ) := by
  by_cases hD : 1 ≤ cap n x - (dep T x : ℤ)
  · have h1 := site_deficit_log_sharp n T hn h x hD
    have h2 : Nat.log 2 (n - (cap n x - (dep T x : ℤ)).toNat) ≤ Nat.log 2 (n - 1) :=
      Nat.log_mono_right (by omega)
    have h3 : (Nat.log 2 (n - (cap n x - (dep T x : ℤ)).toNat) : ℤ) ≤ (Nat.log 2 (n - 1) : ℤ) := by
      exact_mod_cast h2
    linarith
  · have : (0 : ℤ) ≤ (Nat.log 2 (n - 1) : ℤ) := Int.natCast_nonneg _
    omega

/-- **Ferudun's per-site bound.**  For `n ≥ 2`, at the `n`-th return every site has at most
`⌊log₂ (n - 1)⌋` unused exits. -/
theorem site_deficit_log_pred (n T : ℕ) (hn : 2 ≤ n) (h : a n = some T) (x : ℤ) :
    cap n x - (dep T x : ℤ) ≤ (Nat.log 2 (n - 1) : ℤ) :=
  site_deficit_log_pred' n T (by omega) h x

end OeisA399658

#print axioms OeisA399658.site_deficit_log_sharp
#print axioms OeisA399658.site_deficit_log_pred
