import OeisProofs.A399658.Exact
import Mathlib.FieldTheory.Finite.Basic

/-!
# A logarithmic bound on the deficit of the A399658 return time

With `Bad n i` as in `Exact.lean`, call a coordinate `R` in `[i + 1, 2 n - i]` *good at level
`i`* when `¬ Bad n i R`.  Good coordinates at level `i` are closed under doubling modulo
`2 n + 1 - 2 i` (`bad_half`), and a coordinate that is good at level `i + 1` is good at level
`i` (`bad_up`).  Doubling a run of consecutive coordinates that are good at level `j + 1`,
once with the level-`j` doubling and once with the level-`(j+1)` doubling, gives two interleaved
progressions, hence a run of twice the length that is good at level `j`.  So a coordinate that
is good at level `i` forces `2 ^ i` consecutive good coordinates at level `0` (`good_run`), and
these avoid `n + 1`, so `2 ^ i ≤ n`.

Consequences: `bad_of_large` (no good coordinates at levels `i` with `n < 2 ^ i`),
`return_time_log_lower_bound`: `n (n + 1) ≤ a n + 2 n (log₂ n + 1)`, and `site_deficit_log`:
at the `n`-th return every site has at most `log₂ n + 1` unused exits.  Here `log₂` is
`Nat.log 2`, the floor of the base-2 logarithm.
-/

namespace OeisA399658

theorem two_pow_period (n i : ℕ) (hi : i ≤ n) :
    ∃ L : ℕ, 0 < L ∧ (2 : ℤ) ^ L ≡ 1 [ZMOD (2 * (n : ℤ) + 1 - 2 * i)] := by
  have hc : Nat.Coprime 2 (2 * n + 1 - 2 * i) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  refine ⟨Nat.totient (2 * n + 1 - 2 * i), Nat.totient_pos.2 (by omega), ?_⟩
  have h := Nat.ModEq.pow_totient hc
  have h2 := Int.natCast_modEq_iff.2 h
  have e : ((2 * n + 1 - 2 * i : ℕ) : ℤ) = 2 * (n : ℤ) + 1 - 2 * i := by omega
  rw [e] at h2
  push_cast at h2
  exact h2

theorem cancel_two_gen (m c A B : ℤ) (hm : m = 2 * c + 1) (h : 2 * A ≡ 2 * B [ZMOD m]) :
    A ≡ B [ZMOD m] := by
  rw [Int.modEq_iff_dvd] at *
  obtain ⟨d, hd⟩ := h
  subst hm
  exact ⟨(B - A) - c * d, by linear_combination (-c) * hd⟩

theorem modEq_of_eq {a b m : ℤ} (h : a = b) : a ≡ b [ZMOD m] := h ▸ Int.ModEq.refl a

theorem half_step (m c : ℤ) (hm : m = 2 * c + 1) (L : ℕ) (hL : 0 < L)
    (hper : (2 : ℤ) ^ L ≡ 1 [ZMOD m]) (j : ℕ) (A B S : ℤ) (h : B ≡ 2 * A [ZMOD m])
    (hb : B ≡ 2 ^ j * S [ZMOD m]) : A ≡ 2 ^ (j + L - 1) * S [ZMOD m] := by
  apply cancel_two_gen m c _ _ hm
  have e : (2 : ℤ) * (2 ^ (j + L - 1) * S) = 2 ^ j * 2 ^ L * S := by
    rw [← mul_assoc, ← pow_succ', ← pow_add]
    congr 2
    omega
  rw [e]
  have h1 := (hper.mul_left ((2 : ℤ) ^ j)).mul_right S
  rw [mul_one] at h1
  exact h.symm.trans (hb.trans h1.symm)

/-- `Bad n i` is closed under halving modulo `2 n + 1 - 2 i`. -/
theorem bad_half (n i : ℕ) (hi : i ≤ n) (R R' : ℤ)
    (h : R' - i ≡ 2 * (R - i) [ZMOD (2 * (n : ℤ) + 1 - 2 * i)]) (hb : Bad n i R') :
    Bad n i R := by
  obtain ⟨L, hL, hper⟩ := two_pow_period n i hi
  cases i with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, sub_zero] at h hper
    obtain ⟨j, hj⟩ := (bad_zero_iff n R').1 hb
    refine (bad_zero_iff n R).2 ⟨j + L - 1, ?_⟩
    have h3 := half_step (2 * (n : ℤ) + 1) n rfl L hL hper j R R' 1 h (by rw [mul_one]; exact hj)
    rw [mul_one] at h3
    exact h3
  | succ i =>
    push_cast at h hper
    obtain ⟨j, b, hb1, hb2, hb3, hj⟩ := (bad_succ_iff n i R').1 hb
    refine (bad_succ_iff n i R).2 ⟨j + L - 1, b, hb1, hb2, hb3, ?_⟩
    exact half_step _ ((n : ℤ) - i - 1) (by ring) L hL hper j _ _ _ h hj

/-- A coordinate that is bad at level `i` and still in range at level `i + 1` is bad there. -/
theorem bad_up (n i : ℕ) (R : ℤ) (h1 : (i : ℤ) + 2 ≤ R) (h2 : R ≤ 2 * n - i - 1)
    (hb : Bad n i R) : Bad n (i + 1) R :=
  (bad_succ_iff n i R).2 ⟨0, R, h1, h2, hb, by rw [pow_zero, one_mul]⟩

theorem bad_mid (n i : ℕ) (hi : i < n) : Bad n i ((n : ℤ) + 1) := by
  induction i with
  | zero => exact bad_origin n
  | succ i ih => exact bad_up n i _ (by omega) (by omega) (ih (by omega))

/-- A good coordinate at level `j + k` forces `2 ^ k` consecutive good coordinates at
level `j`. -/
theorem good_run (n : ℕ) : ∀ k j : ℕ, j + k < n → ∀ s : ℤ, ((j + k : ℕ) : ℤ) + 1 ≤ s →
    s ≤ 2 * n - ((j + k : ℕ) : ℤ) → ¬ Bad n (j + k) s →
    ∃ P : ℤ, ∀ R : ℤ, P ≤ R → R < P + 2 ^ k →
      ((j : ℤ) + 1 ≤ R ∧ R ≤ 2 * n - j) ∧ ¬ Bad n j R := by
  intro k
  induction k with
  | zero =>
    intro j hj s h1 h2 hb
    refine ⟨s, fun R hR1 hR2 => ?_⟩
    rw [pow_zero] at hR2
    have : R = s := by omega
    subst this
    rw [Nat.add_zero] at h1 h2 hb
    exact ⟨⟨h1, h2⟩, hb⟩
  | succ k ih =>
    intro j hj s h1 h2 hb
    have e : j + (k + 1) = (j + 1) + k := by omega
    rw [e] at h1 h2 hb
    obtain ⟨P, hP⟩ := ih (j + 1) (by omega) s h1 h2 hb
    have hmid : ¬ (P ≤ (n : ℤ) + 1 ∧ (n : ℤ) + 1 < P + 2 ^ k) := fun ⟨u, v⟩ =>
      (hP _ u v).2 (bad_mid n (j + 1) (by omega))
    have e2 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [e2]
    have hw : (0 : ℤ) < 2 ^ k := by positivity
    generalize (2 : ℤ) ^ k = w at hP hmid hw ⊢
    by_cases hc : P + w ≤ (n : ℤ) + 1
    · -- the run lies in the lower half
      refine ⟨2 * P - j - 1, fun x hx1 hx2 => ?_⟩
      rcases Int.emod_two_eq_zero_or_one (x + j) with he | ho
      · obtain ⟨hr, hnb⟩ := hP ((x + j) / 2) (by omega) (by omega)
        push_cast at hr
        refine ⟨⟨by omega, by omega⟩, fun hbx => hnb ?_⟩
        refine bad_up n j _ (by omega) (by omega) ?_
        exact bad_half n j (by omega) _ x (modEq_of_eq (by omega)) hbx
      · obtain ⟨hr, hnb⟩ := hP ((x + j + 1) / 2) (by omega) (by omega)
        push_cast at hr
        refine ⟨⟨by omega, by omega⟩, fun hbx => hnb ?_⟩
        have hb1 := bad_up n j x (by omega) (by omega) hbx
        exact bad_half n (j + 1) (by omega) _ x (modEq_of_eq (by push_cast; omega)) hb1
    · -- the run lies in the upper half
      refine ⟨2 * P - (2 * n + 1) + j, fun x hx1 hx2 => ?_⟩
      rcases Int.emod_two_eq_zero_or_one (x - j + 2 * n + 1) with he | ho
      · obtain ⟨hr, hnb⟩ := hP ((x - j + 2 * n + 1) / 2) (by omega) (by omega)
        push_cast at hr
        refine ⟨⟨by omega, by omega⟩, fun hbx => hnb ?_⟩
        refine bad_up n j _ (by omega) (by omega) ?_
        refine bad_half n j (by omega) _ x ?_ hbx
        rw [Int.modEq_iff_dvd]
        exact ⟨1, by omega⟩
      · obtain ⟨hr, hnb⟩ := hP ((x - j + 2 * n) / 2) (by omega) (by omega)
        push_cast at hr
        refine ⟨⟨by omega, by omega⟩, fun hbx => hnb ?_⟩
        have hb1 := bad_up n j x (by omega) (by omega) hbx
        refine bad_half n (j + 1) (by omega) _ x ?_ hb1
        rw [Int.modEq_iff_dvd]
        exact ⟨1, by push_cast; omega⟩

/-- At a level `i` with `n < 2 ^ i`, every coordinate in range is bad. -/
theorem bad_of_large (n i : ℕ) (hi : i < n) (hbig : n < 2 ^ i) (R : ℤ)
    (h1 : (i : ℤ) + 1 ≤ R) (h2 : R ≤ 2 * n - i) : Bad n i R := by
  by_contra hb
  have hrun := good_run n i 0
  simp only [Nat.cast_zero, zero_add, sub_zero] at hrun
  obtain ⟨P, hP⟩ := hrun hi R h1 h2 hb
  have hmid : ¬ (P ≤ (n : ℤ) + 1 ∧ (n : ℤ) + 1 < P + 2 ^ i) := fun ⟨u, v⟩ =>
    (hP _ u v).2 (bad_origin n)
  have hbig' : (n : ℤ) < 2 ^ i := by exact_mod_cast hbig
  have hw : (0 : ℤ) < 2 ^ i := by positivity
  generalize (2 : ℤ) ^ i = w at hP hmid hbig' hw
  have hA := (hP P le_rfl (by omega)).1
  have hB := (hP (P + w - 1) (by omega) (by omega)).1
  omega

theorem badSet_full (n i : ℕ) (hi : i < n) (hbig : n < 2 ^ i) :
    (badSet n i).card = 2 * n - 2 * i := by
  have h : badSet n i = Finset.Icc ((i : ℤ) + 1) (2 * n - i) := by
    ext R
    rw [mem_badSet, Finset.mem_Icc]
    exact ⟨fun h => h.1, fun h => ⟨h, bad_of_large n i hi hbig R h.1 h.2⟩⟩
  rw [h, Int.card_Icc]
  omega

/-- The `n`-th return time is at least `n (n + 1) - 2 n (log₂ n + 1)`. -/
theorem return_time_log_lower_bound (n T : ℕ) (h : a n = some T) :
    n * (n + 1) ≤ T + 2 * n * (Nat.log 2 n + 1) := by
  have hT := return_time_exact n T h
  have hpt : ∀ i ∈ Finset.range n, 2 * n - 2 * i ≤
      (badSet n i).card + (if i < Nat.log 2 n + 1 then 2 * n else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    split_ifs with hL
    · omega
    · have hbig : n < 2 ^ i :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) n)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [badSet_full n i hi hbig]
      omega
  have h1 := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← hT] at h1
  have h2 : ∑ i ∈ Finset.range n, (if i < Nat.log 2 n + 1 then 2 * n else 0)
      ≤ 2 * n * (Nat.log 2 n + 1) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hc : ((Finset.range n).filter (fun i => i < Nat.log 2 n + 1)).card
        ≤ Nat.log 2 n + 1 := by
      calc _ ≤ (Finset.range (Nat.log 2 n + 1)).card :=
            Finset.card_le_card (fun i hi => by
              rw [Finset.mem_filter] at hi
              exact Finset.mem_range.2 hi.2)
        _ = Nat.log 2 n + 1 := Finset.card_range _
    calc _ ≤ (Nat.log 2 n + 1) * (2 * n) := Nat.mul_le_mul_right _ hc
      _ = 2 * n * (Nat.log 2 n + 1) := by ring
  have h3 := sum_full n n le_rfl
  have h4 : n * (n + 1) = n * n + n := by ring
  have h5 : 2 * n * n = n * n + n * n := by ring
  omega

/-- At the `n`-th return, every site has at most `log₂ n + 1` unused exits.  (The sequence
author's conjectured bound of `3` unused exits fails at `n = 2 ^ 63`, see `Local.lean`.) -/
theorem site_deficit_log (n T : ℕ) (hn : 1 ≤ n) (h : a n = some T) (x : ℤ) :
    cap n x - (dep T x : ℤ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℤ) := by
  by_contra hcon
  push Not at hcon
  have hi : ((Nat.log 2 n + 1 : ℕ) : ℤ) < cap n x := by omega
  obtain ⟨-, hr1, hr2⟩ := site_range x (Nat.log 2 n + 1) hi
  have hLn : Nat.log 2 n + 1 < n := by omega
  have hbig : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hb := bad_of_large n (Nat.log 2 n + 1) hLn hbig _ hr1 hr2
  have := (used_iff_bad hn h x (Nat.log 2 n + 1) hi).2 hb
  omega

end OeisA399658

#print axioms OeisA399658.good_run
#print axioms OeisA399658.bad_of_large
#print axioms OeisA399658.return_time_log_lower_bound
#print axioms OeisA399658.site_deficit_log
