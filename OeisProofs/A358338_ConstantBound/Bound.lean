import OeisProofs.A358338_ConstantBound.Total
import OeisProofs.A358338_Growth.Growth

/-!
# A358338: `a n ≤ √(2 n) + C`, conditional on the full pairs at levels `≥ 3`

`HB K` says: at every even record, the number of sites at levels `l ≥ 3` lying in full pairs
(`Σ_{l ≥ 3} |B_l|`) is at most `K (2 D - 2)`.  Under `HB K` the total deficit is
`≤ (K + 3) (2 D - 2)` and the running maximum exceeds `√(2 n)` by at most `2 K + 7`.
(Numerically `B_l = ∅` for all `l ≥ 3` at every even record up to `10^5`, i.e. `HB 0`
holds there.)
-/

namespace OeisA358338

open Finset

/-- The hypothesis: few full pairs at levels `≥ 3` at every even record. -/
def HB (K : ℕ) : Prop :=
  ∀ D T, AtRec D T → ∑ l ∈ Ico 3 (2 * D), (Bl D T l).card ≤ K * (2 * D - 2)

/-- Reaching `2 D - 2` by time `t` passes through an even-record state `AtRec D T`, `T < t`. -/
theorem atRec_of_reach (D : ℕ) (hD : 3 ≤ D) (t : ℕ) (ht : 2 * D - 2 ≤ pos t) :
    ∃ T, T < t ∧ AtRec D T := by
  have hex : ∃ u, 2 * D - 2 ≤ pos u := ⟨t, ht⟩
  set t0 := Nat.find hex with ht0
  have h0 : 2 * D - 2 ≤ pos t0 := Nat.find_spec hex
  have hmin : ∀ s, s < t0 → pos s < 2 * D - 2 := by
    intro s hs
    have := Nat.find_min hex hs
    omega
  have hle : t0 ≤ t := Nat.find_min' hex ht
  obtain ⟨h1, hp1, hpt⟩ := first_exceed (2 * D - 2) t0 (by omega) h0 hmin
  have hdep : dep (t0 - 1) 1 + 2 = 2 * D := by
    have := pos_succ (t0 - 1)
    rw [show t0 - 1 + 1 = t0 by omega, hpt, hp1] at this
    omega
  have hnr : NoRec D (t0 - 1) := by
    intro s hs ⟨hs1, hs2⟩
    have := pos_succ s
    rw [hs1] at this
    have := hmin (s + 1) (by omega)
    omega
  exact ⟨t0 - 1, by omega, hD, hp1, hdep, hnr⟩

/-- **Hitting times under `HB K`.** -/
theorem hit_lower_HB {K : ℕ} (hK : HB K) (D : ℕ) (hD : 3 ≤ D) (t : ℕ) (ht : 2 * D - 2 ≤ pos t) :
    ∑ x ∈ range (2 * D - 2), cap D x + 1 ≤ t + (K + 3) * (2 * D - 2) := by
  obtain ⟨T, hT, hat⟩ := atRec_of_reach D hD t ht
  have h1 := time_lower_pairs hat
  have h2 := hK D T hat
  have e : (K + 3) * (2 * D - 2) = K * (2 * D - 2) + 3 * (2 * D - 2) := by ring
  omega

/-- **Upper bound on `a` under `HB K`.** `a n ≤ √(2 n) + 2 K + 7`. -/
theorem a_upper_HB {K : ℕ} (hK : HB K) (n : ℕ) (hn : 1 ≤ n) :
    a n ≤ Nat.sqrt (2 * n) + 2 * K + 7 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [a_eq_pos]
  set v := pos t with hv
  by_cases hv3 : v ≤ 3
  · omega
  set D := (v + 2) / 2 with hDdef
  have hD : 3 ≤ D := by omega
  have hN : 2 * D - 2 ≤ v := by omega
  have hN' : v ≤ 2 * D - 2 + 1 := by omega
  have h1 := hit_lower_HB hK D hD t (by omega)
  have h2 := sum_cap_lower D hD
  set N := 2 * D - 2
  set c := K + 3
  set s := Nat.sqrt (2 * (t + 1))
  have hc : c * N = N * c := mul_comm _ _
  have hkey : N * N + 4 ≤ 2 * (t + 1) + 2 * (N * c) := by omega
  have hsq : 2 * (t + 1) < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  by_contra hcon
  have hbig : s + 2 * c + 1 ≤ N := by omega
  have h5 : N * (s + 2 * c + 1) ≤ N * N := Nat.mul_le_mul le_rfl hbig
  have h6 : (s + 1) * (s + 1) ≤ N * (s + 1) := Nat.mul_le_mul (by omega) le_rfl
  have e : N * (s + 2 * c + 1) = N * (s + 1) + 2 * (N * c) := by ring
  omega

end OeisA358338
