import OeisProofs.Fold_A399658_A401747.Exact2
import OeisProofs.Fold_A399658_A401747.Converse

/-!
# The equality case of `A399658 (n) ≤ 2 · A401747 (n)`

Statement and paper proof due to Alper Ferudun (revised proofs file, section
"RELATION WITH A401747"); machine-checked here.

For `n ≥ 1`: `a399658 n = 2 · a401747 n` iff `-1` is a power of `2` modulo `2 n + 1`
(`a399658_eq_two_mul_a401747_iff`).

* `a399658 n = ∑_{i<n} |B_i|` (`return_time_exact`) and `a401747 n = ∑_{i<n} |S n i|`
  (`a401747_exact`), with `|B_i| ≤ 2 |S n i|` (`card_badSet_le_two`).
* If `2 ^ k ≡ -1`, every `B_i` is closed under the mirror `R ↦ 2 n + 1 - R` (`bad_mirror`:
  level `0` directly, higher levels by induction on the definition of `Bad`), so `S n i` and its
  mirror image are disjoint subsets of `B_i` (`unfold_bad`), and `|B_i| = 2 |S n i|`.
* Conversely, equality forces `|B_0| = 2 |S n 0|`, hence `B_0 ∩ [1, n] = S n 0 ∋ n`, so
  `n ≡ 2 ^ j` and `2 ^ (j + 1) ≡ 2 n ≡ -1 (mod 2 n + 1)`.
-/

namespace OeisFold

/-- The mirror `R ↦ 2 n + 1 - R` preserves every level `B_i` once it preserves `B_0`, i.e.
once `-1` is a power of `2` modulo `2 n + 1`. -/
theorem bad_mirror (n : ℕ) (hk : ∃ k : ℕ, (2 : ℤ) ^ k ≡ -1 [ZMOD (2 * (n : ℤ) + 1)]) :
    ∀ i : ℕ, ∀ R : ℤ, OeisA399658.Bad n i R → OeisA399658.Bad n i (2 * (n : ℤ) + 1 - R) := by
  obtain ⟨k, hk⟩ := hk
  intro i
  induction i with
  | zero =>
    intro R hR
    obtain ⟨j, hj⟩ := hR
    refine ⟨k + j, ?_⟩
    rw [Int.modEq_iff_dvd] at hj hk ⊢
    obtain ⟨c, hc⟩ := hj
    obtain ⟨d, hd⟩ := hk
    refine ⟨-1 - c - 2 ^ j * d, ?_⟩
    rw [pow_add]
    linear_combination (-(2 : ℤ) ^ j) * hd - hc
  | succ i ih =>
    intro R hR
    obtain ⟨j, b, hb1, hb2, hb, hc⟩ := hR
    refine ⟨j, 2 * (n : ℤ) + 1 - b, by omega, by omega, ih b hb, ?_⟩
    rw [Int.modEq_iff_dvd] at hc ⊢
    obtain ⟨c, hc⟩ := hc
    exact ⟨2 ^ j - 1 - c, by linear_combination (-1 : ℤ) * hc⟩

open scoped Classical in
/-- The part of `B_i` in `[1, n]` lies in `S n i`. -/
theorem badSet_low_subset (n i : ℕ) (hi : i < n) :
    (OeisA399658.badSet n i).filter (fun R => R ≤ (n : ℤ)) ⊆ S n i := by
  intro R hR
  rw [Finset.mem_filter, OeisA399658.mem_badSet] at hR
  obtain ⟨⟨⟨h1, h2⟩, hb⟩, hle⟩ := hR
  have hf := fold_bad n i hi R h1 h2 hb
  have e : fold n R = R := by unfold fold; split_ifs; rfl
  rw [e] at hf
  rw [mem_S]
  exact ⟨⟨by omega, hle⟩, h1, hf⟩

open scoped Classical in
/-- The part of `B_i` above `n` injects into `S n i` by the mirror. -/
theorem card_badSet_high_le (n i : ℕ) (hi : i < n) :
    ((OeisA399658.badSet n i).filter (fun R => ¬ R ≤ (n : ℤ))).card ≤ (S n i).card := by
  apply Finset.card_le_card_of_injOn (fun R => 2 * (n : ℤ) + 1 - R)
  · intro R hR
    have hR' : R ∈ (OeisA399658.badSet n i).filter (fun R => ¬ R ≤ (n : ℤ)) := hR
    rw [Finset.mem_filter, OeisA399658.mem_badSet] at hR'
    obtain ⟨⟨⟨h1, h2⟩, hb⟩, hle⟩ := hR'
    have hf := fold_bad n i hi R h1 h2 hb
    have e : fold n R = 2 * (n : ℤ) + 1 - R := by unfold fold; split_ifs; rfl
    rw [e] at hf
    show 2 * (n : ℤ) + 1 - R ∈ S n i
    rw [mem_S]
    exact ⟨⟨by omega, by omega⟩, by omega, hf⟩
  · intro R _ R' _ he
    simp only at he
    omega

open scoped Classical in
/-- Under mirror symmetry, `|B_i| ≥ 2 |S n i|`. -/
theorem two_card_S_le (n i : ℕ) (hi : i < n)
    (hsym : ∀ R : ℤ, OeisA399658.Bad n i R → OeisA399658.Bad n i (2 * (n : ℤ) + 1 - R)) :
    2 * (S n i).card ≤ (OeisA399658.badSet n i).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := OeisA399658.badSet n i)
    (fun R => R ≤ (n : ℤ))
  -- every `I ∈ S n i` and its mirror are bad for A399658
  have hboth : ∀ I ∈ S n i, OeisA399658.Bad n i I ∧
      OeisA399658.Bad n i (2 * (n : ℤ) + 1 - I) := by
    intro I hI
    rw [mem_S] at hI
    rcases unfold_bad n hI.2.2 with hb | hb
    · exact ⟨hb, hsym I hb⟩
    · have := hsym _ hb
      rw [show 2 * (n : ℤ) + 1 - (2 * (n : ℤ) + 1 - I) = I by ring] at this
      exact ⟨this, hb⟩
  have hA : (S n i).card ≤ ((OeisA399658.badSet n i).filter (fun R => R ≤ (n : ℤ))).card := by
    apply Finset.card_le_card
    intro I hI
    have hb := (hboth I hI).1
    rw [mem_S] at hI
    rw [Finset.mem_filter, OeisA399658.mem_badSet]
    exact ⟨⟨⟨hI.2.1, by omega⟩, hb⟩, hI.1.2⟩
  have hB : (S n i).card ≤
      ((OeisA399658.badSet n i).filter (fun R => ¬ R ≤ (n : ℤ))).card := by
    apply Finset.card_le_card_of_injOn (fun I => 2 * (n : ℤ) + 1 - I)
    · intro I hI
      have hb := (hboth I hI).2
      rw [Finset.mem_coe, mem_S] at hI
      show 2 * (n : ℤ) + 1 - I ∈ (OeisA399658.badSet n i).filter (fun R => ¬ R ≤ (n : ℤ))
      rw [Finset.mem_filter, OeisA399658.mem_badSet]
      exact ⟨⟨⟨by omega, by omega⟩, hb⟩, by omega⟩
    · intro I _ I' _ he
      simp only at he
      omega
  omega

/-- **Equality case** (Ferudun).  For `n ≥ 1`, `a399658 n = 2 · a401747 n` if and only if
`-1` is a power of `2` modulo `2 n + 1`. -/
theorem a399658_eq_two_mul_a401747_iff (n T T' : ℕ) (hn : 1 ≤ n)
    (h : OeisA399658.a n = some T) (h' : OeisA401747.a n = some T') :
    T = 2 * T' ↔ ∃ k : ℕ, (2 : ℤ) ^ k ≡ -1 [ZMOD (2 * (n : ℤ) + 1)] := by
  classical
  have hT := OeisA399658.return_time_exact n T h
  have hT' := a401747_exact n T' h'
  have hle : ∀ i ∈ Finset.range n,
      (OeisA399658.badSet n i).card ≤ 2 * (S n i).card :=
    fun i hi => card_badSet_le_two n i (Finset.mem_range.1 hi)
  constructor
  · intro heq
    -- termwise equality, in particular at level `0`
    have hsum : ∑ i ∈ Finset.range n, (OeisA399658.badSet n i).card =
        ∑ i ∈ Finset.range n, 2 * (S n i).card := by
      rw [← Finset.mul_sum, ← hT, ← hT']
      exact heq
    have h0 := (Finset.sum_eq_sum_iff_of_le hle).1 hsum 0 (Finset.mem_range.2 hn)
    have hsplit := Finset.card_filter_add_card_filter_not (s := OeisA399658.badSet n 0)
      (fun R => R ≤ (n : ℤ))
    have hsub := badSet_low_subset n 0 hn
    have hhigh := card_badSet_high_le n 0 hn
    have hlow := Finset.card_le_card hsub
    have heqS : (OeisA399658.badSet n 0).filter (fun R => R ≤ (n : ℤ)) = S n 0 :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hnS : (n : ℤ) ∈ S n 0 := by
      rw [mem_S]
      exact ⟨⟨by omega, le_rfl⟩, by push_cast; omega, OeisA401747.Bad.root⟩
    rw [← heqS, Finset.mem_filter, OeisA399658.mem_badSet] at hnS
    obtain ⟨j, hj⟩ := hnS.1.2
    refine ⟨j + 1, ?_⟩
    rw [Int.modEq_iff_dvd] at hj ⊢
    obtain ⟨c, hc⟩ := hj
    exact ⟨-2 * c - 1, by rw [pow_succ]; linear_combination (-2 : ℤ) * hc⟩
  · intro hk
    have hsym := bad_mirror n hk
    have hge : ∑ i ∈ Finset.range n, 2 * (S n i).card ≤
        ∑ i ∈ Finset.range n, (OeisA399658.badSet n i).card :=
      Finset.sum_le_sum fun i hi => two_card_S_le n i (Finset.mem_range.1 hi) (hsym i)
    rw [← Finset.mul_sum, ← hT', ← hT] at hge
    have := a399658_le_two_mul_a401747 n T T' h h'
    omega

end OeisFold

#print axioms OeisFold.bad_mirror
#print axioms OeisFold.a399658_eq_two_mul_a401747_iff
