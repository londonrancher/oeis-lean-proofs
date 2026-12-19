import OeisProofs.A399658.Upper
import OeisProofs.A399658.Sqrt

/-!
# An exact description of the A399658 return time

At the `n`-th return (`n ≥ 1`), for a site `x` that has an exit with reverse index `i`
(that is, `i < cap n x`), that exit has been used if and only if the mirrored coordinate
`n + 1 - x` lies in `Bad n i` (`used_iff_bad`).  Summing, the `n`-th return time equals
`∑_{i<n} (badSet n i).card` (`return_time_exact`).  This is a layered description (one
closure under doubling modulo `2n + 1 - 2i` per level `i`), not a closed form.

`return_time_eq_max_iff` is the equality case `a n = n (n + 1)`.  For `n ≥ 1` its right-hand
side is the statement that `2` generates all nonzero residues modulo `2n + 1`; that criterion
is stated in the OEIS entry by the sequence's author, and the layer process itself is described
in the author's proofs file.  What this file adds is a machine-checked proof.
-/

namespace OeisA399658

/-- `Used n T i x`: the site `x` has an exit with reverse index `i`, and that exit was used
among the first `T` jumps. -/
def Used (n T i : ℕ) (x : ℤ) : Prop := (i : ℤ) < cap n x ∧ cap n x - i ≤ dep T x

theorem src_cap {n : ℕ} (x : ℤ) (i : ℕ) (hi : (i : ℤ) < cap n x) :
    (i : ℤ) < cap n (src n x i) := by
  unfold src cap at *
  split_ifs at hi ⊢ <;> omega

theorem src_inj {n : ℕ} (x x' : ℤ) (i : ℕ) (hi : (i : ℤ) < cap n x) (hi' : (i : ℤ) < cap n x')
    (h : src n x i = src n x' i) : x = x' := by
  unfold src cap at *
  split_ifs at hi hi' h <;> omega

theorem src_modEq {n : ℕ} (x : ℤ) (i : ℕ) :
    (n : ℤ) + 1 - x - i ≡ 2 * ((n : ℤ) + 1 - src n x i - i)
      [ZMOD (2 * (n : ℤ) + 1 - 2 * i)] := by
  rw [Int.modEq_iff_dvd]
  unfold src
  split_ifs with h
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩

theorem cancel_two {n i : ℕ} (A B : ℤ)
    (h : 2 * A ≡ 2 * B [ZMOD (2 * (n : ℤ) + 1 - 2 * i)]) :
    A ≡ B [ZMOD (2 * (n : ℤ) + 1 - 2 * i)] := by
  rw [Int.modEq_iff_dvd] at *
  obtain ⟨c, hc⟩ := h
  exact ⟨(B - A) - ((n : ℤ) - i) * c, by linear_combination (-((n : ℤ) - i)) * hc⟩

theorem site_range {n : ℕ} (x : ℤ) (i : ℕ) (hi : (i : ℤ) < cap n x) :
    (-(n : ℤ) ≤ x ∧ x ≤ n) ∧ (i : ℤ) + 1 ≤ (n : ℤ) + 1 - x ∧ (n : ℤ) + 1 - x ≤ 2 * n - i := by
  unfold cap at hi
  split_ifs at hi <;> omega

/-- If the set of sites whose exit `j` was used is closed under `src · j`, it is also closed
in the forward direction (an injective self-map of a finite set is onto). -/
theorem used_forward {n T : ℕ} (j : ℕ)
    (hA : ∀ x, Used n T j x → Used n T j (src n x j))
    (x : ℤ) (hx : (j : ℤ) < cap n x) (hu : Used n T j (src n x j)) : Used n T j x := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, ∀ z, z ∈ S ↔ ((-(n : ℤ) ≤ z ∧ z ≤ n) ∧ Used n T j z) :=
    ⟨(Finset.Icc (-(n : ℤ)) n).filter (fun z => Used n T j z), fun z => by
      rw [Finset.mem_filter, Finset.mem_Icc]⟩
  have hmaps : ∀ z ∈ S, src n z j ∈ S := by
    intro z hz
    rw [hS] at hz ⊢
    have h1 := hA z hz.2
    exact ⟨(site_range _ j h1.1).1, h1⟩
  have hinj : Set.InjOn (fun z => src n z j) (S : Set ℤ) := by
    intro z hz z' hz' he
    have h1 := (hS z).1 hz
    have h2 := (hS z').1 hz'
    exact src_inj z z' j h1.2.1 h2.2.1 he
  have himg : S.image (fun z => src n z j) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact hmaps z hz
    · rw [Finset.card_image_of_injOn hinj]
  have hmem : src n x j ∈ S.image (fun z => src n z j) := by
    rw [himg, hS]
    exact ⟨(site_range _ j hu.1).1, hu⟩
  obtain ⟨z, hz, he⟩ := Finset.mem_image.1 hmem
  have hz' := (hS z).1 hz
  have hzx : z = x := src_inj z x j hz'.2.1 hx he
  rw [← hzx]
  exact hz'.2

/-- Backward closure: if exit `i` of `x` was used by the `n`-th return, then the jump with
reverse index `i` landing on `x` was made, so exit `i` of its source was used. Moreover the
unused exits of a site are exactly those with the smallest reverse indices. -/
theorem used_src {n T : ℕ} (hT : pos T = 0) (hd : dep T 0 = n) (i : ℕ) :
    ∀ x, Used n T i x → Used n T i (src n x i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro x hx
    obtain ⟨hi, hu⟩ := hx
    have hW : Within n T := within_of_dep_zero n T (by omega)
    have hcap := dep_le_cap n T x (by omega)
    have hcm := card_missSet hT hd x
    have hsub : Finset.range (cap n x - dep T x).toNat ⊆ missSet n T x := by
      intro j hj
      rw [Finset.mem_range] at hj
      by_contra hcon
      have hjh : j ∈ hitSet n T x := by
        unfold missSet at hcon
        rw [Finset.mem_sdiff, Finset.mem_range] at hcon
        by_contra h'
        exact hcon ⟨by omega, h'⟩
      unfold hitSet at hjh
      obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 hjh
      rw [Finset.mem_filter, Finset.mem_range] at hs
      have hse' : (ri n s).toNat = j := hse
      have h0 := hW s hs.1
      have hrj : ri n s = (j : ℤ) := by omega
      have hused := hit_used (n := n) hs.1
      rw [hs.2, hrj] at hused
      have hjlt : j < i := by omega
      have hcs := src_cap (n := n) x j (by omega)
      have hfw := used_forward j (ih j hjlt) x (by omega) ⟨hcs, hused⟩
      have := hfw.2
      omega
    have heq : Finset.range (cap n x - dep T x).toNat = missSet n T x := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_range]
      omega
    have hih : i ∈ hitSet n T x := by
      by_contra h'
      have hm : i ∈ missSet n T x := by
        unfold missSet
        rw [Finset.mem_sdiff, Finset.mem_range]
        exact ⟨by omega, h'⟩
      rw [← heq, Finset.mem_range] at hm
      omega
    unfold hitSet at hih
    obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 hih
    rw [Finset.mem_filter, Finset.mem_range] at hs
    have hse' : (ri n s).toNat = i := hse
    have h0 := hW s hs.1
    have hri : ri n s = (i : ℤ) := by omega
    have hused := hit_used (n := n) hs.1
    rw [hs.2, hri] at hused
    exact ⟨src_cap x i hi, hused⟩

/-- Used exits with index `i` spread along doubling orbits modulo `2 n + 1 - 2 i`. -/
theorem used_orbit {n T : ℕ} (hT : pos T = 0) (hd : dep T 0 = n) (i : ℕ) (b : ℤ)
    (hb : Used n T i b) (j : ℕ) :
    ∀ x, (i : ℤ) < cap n x →
      (n : ℤ) + 1 - x - i ≡ 2 ^ j * ((n : ℤ) + 1 - b - i) [ZMOD (2 * (n : ℤ) + 1 - 2 * i)] →
      Used n T i x := by
  induction j with
  | zero =>
    intro x hx hc
    rw [pow_zero, one_mul] at hc
    have h1 := site_range x i hx
    have h2 := site_range b i hb.1
    have hdvd := Int.modEq_iff_dvd.1 hc
    have hzero : (n : ℤ) + 1 - b - i - ((n : ℤ) + 1 - x - i) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdvd
      rw [abs_lt]
      constructor <;> omega
    have hxb : x = b := by omega
    rw [hxb]
    exact hb
  | succ j ih =>
    intro x hx hc
    have h1 := src_modEq (n := n) x i
    have h2 : 2 * ((n : ℤ) + 1 - src n x i - i) ≡ 2 * (2 ^ j * ((n : ℤ) + 1 - b - i))
        [ZMOD (2 * (n : ℤ) + 1 - 2 * i)] := by
      have e : (2 : ℤ) ^ (j + 1) * ((n : ℤ) + 1 - b - i) = 2 * (2 ^ j * ((n : ℤ) + 1 - b - i)) := by
        ring
      rw [e] at hc
      exact h1.symm.trans hc
    have h3 := cancel_two _ _ h2
    have h4 := ih (src n x i) (src_cap x i hx) h3
    exact used_forward i (used_src hT hd i) x hx h4

/-- Every bad coordinate has used the corresponding exit. -/
theorem used_of_bad {n T : ℕ} (hn : 1 ≤ n) (hT : pos T = 0) (hd : dep T 0 = n) (i : ℕ) :
    ∀ x, (i : ℤ) < cap n x → Bad n i ((n : ℤ) + 1 - x) → Used n T i x := by
  induction i with
  | zero =>
    intro x hx hbad
    obtain ⟨j, hj⟩ := hbad
    have hcap0 : cap n 0 = n := by unfold cap; simp
    have h0 : Used n T 0 0 := by
      refine ⟨?_, ?_⟩
      · rw [hcap0]; push_cast; omega
      · rw [hcap0, hd]; push_cast; omega
    apply used_orbit hT hd 0 0 h0 (j + 1) x hx
    simp only [Nat.cast_zero, sub_zero, mul_zero]
    refine hj.trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨2 ^ j, by ring⟩
  | succ i ih =>
    intro x hx hbad
    obtain ⟨j, b, hb1, hb2, hb3, hb4⟩ := hbad
    have hcb : ((i : ℤ) + 1) < cap n ((n : ℤ) + 1 - b) := by
      unfold cap; split_ifs <;> omega
    have hbad' : Bad n i ((n : ℤ) + 1 - ((n : ℤ) + 1 - b)) := by
      rwa [show (n : ℤ) + 1 - ((n : ℤ) + 1 - b) = b by ring]
    have hu := ih ((n : ℤ) + 1 - b) (by omega) hbad'
    have hu' : Used n T (i + 1) ((n : ℤ) + 1 - b) := by
      refine ⟨by push_cast; exact hcb, ?_⟩
      have := hu.2
      push_cast
      omega
    apply used_orbit hT hd (i + 1) ((n : ℤ) + 1 - b) hu' j x hx
    push_cast
    rw [show (n : ℤ) + 1 - ((n : ℤ) + 1 - b) - (i + 1) = b - (i + 1) by ring]
    exact hb4

/-- The origin's mirrored coordinate is bad at level `0`. -/
theorem bad_origin (n : ℕ) : Bad n 0 ((n : ℤ) + 1) := by
  obtain ⟨k, hk⟩ := exists_pow_two n 0
  apply bad_base n (k + 1) (by omega)
  rw [Int.modEq_iff_dvd]
  have e : (1 : ℤ) - 2 ^ (k + 1) = -(2 ^ (k + 1 + 0) - 1) := by ring_nf
  rw [e]
  exact (dvd_neg).2 hk

/-- **Exactness.** At the `n`-th return, exit `i` of site `x` has been used if and only if
`n + 1 - x` is bad at level `i`. -/
theorem used_iff_bad {n T : ℕ} (hn : 1 ≤ n) (h : a n = some T) (x : ℤ) (i : ℕ)
    (hi : (i : ℤ) < cap n x) :
    cap n x - i ≤ dep T x ↔ Bad n i ((n : ℤ) + 1 - x) := by
  obtain ⟨hT, hd, -⟩ := a_spec h
  constructor
  · intro hu
    obtain ⟨s, hs, hps, hds⟩ := dep_step_exists T x (cap n x - 1 - i).toNat (by omega)
    have hri : ri n s = (i : ℤ) := by unfold ri; rw [hps, hds]; omega
    have hb := bad_ri n T hd.le (bad_origin n) s hs
    rw [hri, hps] at hb
    simpa using hb
  · intro hb
    exact (used_of_bad hn hT hd i x hi hb).2

open scoped Classical in
/-- The number of departures from `x` is the number of bad levels of its coordinate. -/
theorem dep_eq_card_bad {n T : ℕ} (hn : 1 ≤ n) (h : a n = some T) (x : ℤ) :
    dep T x =
      ((Finset.range (cap n x).toNat).filter fun i => Bad n i ((n : ℤ) + 1 - x)).card := by
  obtain ⟨hT, hd, -⟩ := a_spec h
  have hcap := dep_le_cap n T x hd.le
  have hset : ((Finset.range (cap n x).toNat).filter fun i => Bad n i ((n : ℤ) + 1 - x))
      = Finset.Ico ((cap n x).toNat - dep T x) (cap n x).toNat := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      have := (used_iff_bad hn h x i (by omega)).2 h2
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (used_iff_bad hn h x i (by omega)).1 (by omega)⟩
  rw [hset, Nat.card_Ico]
  omega

open scoped Classical in
/-- Sites with a used exit of index `i` correspond to `badSet n i`. -/
theorem card_bad_sites (n i : ℕ) :
    ((Finset.Icc (-(n : ℤ)) n).filter
      fun x => (i : ℤ) < cap n x ∧ Bad n i ((n : ℤ) + 1 - x)).card = (badSet n i).card := by
  apply Finset.card_nbij' (fun x => (n : ℤ) + 1 - x) (fun R => (n : ℤ) + 1 - R)
  · intro x hx
    beta_reduce
    rw [Finset.mem_coe] at hx ⊢
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    rw [mem_badSet]
    exact ⟨(site_range x i hx.2.1).2, hx.2.2⟩
  · intro R hR
    beta_reduce
    rw [Finset.mem_coe] at hR ⊢
    rw [mem_badSet] at hR
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨by omega, ?_, ?_⟩
    · unfold cap; split_ifs <;> omega
    · rw [show (n : ℤ) + 1 - ((n : ℤ) + 1 - R) = R by ring]; exact hR.2
  · intro x _
    ring
  · intro R _
    ring

open scoped Classical in
/-- **Exact formula.** The `n`-th return time is the total size of the bad sets:
`a n = ∑_{i<n} #{R ∈ [i+1, 2n-i] : Bad n i R}`. -/
theorem return_time_exact (n T : ℕ) (h : a n = some T) :
    T = ∑ i ∈ Finset.range n, (badSet n i).card := by
  obtain ⟨hT, hd, hle⟩ := a_spec h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hle ⊢
    exact hle
  have h1 := sum_dep n T hd.le
  rw [← h1]
  have h2 : ∀ x ∈ Finset.Icc (-(n : ℤ)) n, dep T x =
      ((Finset.range n).filter
        fun i : ℕ => (i : ℤ) < cap n x ∧ Bad n i ((n : ℤ) + 1 - x)).card := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [dep_eq_card_bad hn h x]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have hc : cap n x ≤ n := by unfold cap; split_ifs <;> omega
    constructor
    · rintro ⟨h3, h4⟩
      exact ⟨by omega, by omega, h4⟩
    · rintro ⟨h3, h4, h5⟩
      exact ⟨by omega, h5⟩
  rw [Finset.sum_congr rfl h2, sum_card_filter_comm]
  exact Finset.sum_congr rfl (fun i _ => card_bad_sites n i)

theorem card_badSet_le (n i : ℕ) : (badSet n i).card ≤ 2 * n - 2 * i := by
  classical
  have h1 : (badSet n i).card ≤ (Finset.Icc ((i : ℤ) + 1) (2 * n - i)).card := by
    unfold badSet
    exact Finset.card_filter_le _ _
  rw [Int.card_Icc] at h1
  omega

theorem sum_full (n k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ Finset.range k, (2 * n - 2 * i) + k * k = 2 * n * k + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := ih (by omega)
    have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    have e2 : 2 * n * (k + 1) = 2 * n * k + 2 * n := by ring
    omega

/-- The return time attains Ferudun's upper bound `n (n + 1)` exactly when every residue
`1, …, 2 n` is a power of `2` modulo `2 n + 1`. -/
theorem return_time_eq_max_iff (n : ℕ) :
    a n = some (n * (n + 1)) ↔
      ∀ R : ℤ, 1 ≤ R → R ≤ 2 * n → ∃ j : ℕ, R ≡ 2 ^ j [ZMOD (2 * (n : ℤ) + 1)] := by
  classical
  obtain ⟨T, hT⟩ := a_isSome n
  have hex := return_time_exact n T hT
  have hfull := sum_full n n le_rfl
  have hnn : n * (n + 1) = n * n + n := by ring
  have h2nn : 2 * n * n = n * n + n * n := by ring
  constructor
  · intro h R h1 h2
    rw [hT, Option.some.injEq] at h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h2; omega
    have hle : ∀ i ∈ Finset.range n, (badSet n i).card ≤ 2 * n - 2 * i :=
      fun i _ => card_badSet_le n i
    have hsum : ∑ i ∈ Finset.range n, (badSet n i).card = ∑ i ∈ Finset.range n, (2 * n - 2 * i) := by
      omega
    have h0 := (Finset.sum_eq_sum_iff_of_le hle).1 hsum 0 (Finset.mem_range.2 hn)
    have hsub : badSet n 0 ⊆ Finset.Icc (((0 : ℕ) : ℤ) + 1) (2 * n - ((0 : ℕ) : ℤ)) := by
      unfold badSet
      exact Finset.filter_subset _ _
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Int.card_Icc, h0]; omega)
    have hR : R ∈ badSet n 0 := by
      rw [heq, Finset.mem_Icc]
      push_cast
      omega
    exact ((mem_badSet n 0 R).1 hR).2
  · intro h
    have hcard : ∀ i ∈ Finset.range n, (badSet n i).card = 2 * n - 2 * i := by
      intro i hi
      rw [Finset.mem_range] at hi
      have heq : badSet n i = Finset.Icc ((i : ℤ) + 1) (2 * n - i) := by
        unfold badSet
        apply Finset.filter_true_of_mem
        intro R hR
        rw [Finset.mem_Icc] at hR
        exact bad_mono n 0 i R (h R (by omega) (by omega)) (Nat.zero_le _) hR.1 hR.2
      rw [heq, Int.card_Icc]
      omega
    rw [Finset.sum_congr rfl hcard] at hex
    rw [hT, Option.some.injEq]
    omega

end OeisA399658

#print axioms OeisA399658.used_iff_bad
#print axioms OeisA399658.return_time_exact
#print axioms OeisA399658.return_time_eq_max_iff
