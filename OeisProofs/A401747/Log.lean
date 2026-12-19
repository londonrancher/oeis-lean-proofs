import OeisProofs.A401747.Used

/-!
# A logarithmic bound on the deficit of the A401747 return time

`Good n i I`: `I ∈ [i + 1, n]` and `I` is not bad at level `i`.  Good points are closed under
the level-`i` map (`good_lvl`, using that `lvl n i` is a permutation of `[i + 1, n]`), and a point
good at level `i + 1` is good at level `i` (`good_down`).  A run of consecutive points good at
level `j + 1` maps (by the level-`j` and level-`(j+1)` maps) onto a run of twice the length good
at level `j` (`good_run`), and runs at level `0` avoid the root `n`, so a point good at level `i`
forces `2 ^ i ≤ n - 1` (`bad_of_large`).
-/

namespace OeisA401747

/-- `lvl n i` maps the bad points of level `i` into themselves and is injective, so a point
whose image is bad is bad. -/
theorem bad_back {n : ℕ} (hn : 1 ≤ n) (i : ℕ) (I : ℤ)
    (hb : Bad n i (lvl n i I)) : Bad n i I := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, ∀ z, z ∈ S ↔ (((i : ℤ) + 1 ≤ z ∧ z ≤ n) ∧ Bad n i z) :=
    ⟨(Finset.Icc ((i : ℤ) + 1) (n : ℤ)).filter (fun z => Bad n i z), fun z => by
      rw [Finset.mem_filter, Finset.mem_Icc]⟩
  have hmaps : ∀ z ∈ S, lvl n i z ∈ S := by
    intro z hz
    rw [hS] at hz ⊢
    exact ⟨lvl_range n i z hz.1.1 hz.1.2, Bad.step hz.2⟩
  have hinj : Set.InjOn (fun z => lvl n i z) (S : Set ℤ) := by
    intro z _ z' _ he
    exact lvl_inj n i z z' he
  have himg : S.image (fun z => lvl n i z) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact hmaps z hz
    · rw [Finset.card_image_of_injOn hinj]
  have hmem : lvl n i I ∈ S.image (fun z => lvl n i z) := by
    rw [himg, hS]
    exact ⟨bad_range hn hb, hb⟩
  obtain ⟨z, hz, he⟩ := Finset.mem_image.1 hmem
  have hzI : z = I := lvl_inj n i z I he
  rw [← hzI]
  exact ((hS z).1 hz).2

/-- `I` lies in `[i + 1, n]` and is not bad at level `i`. -/
def Good (n i : ℕ) (I : ℤ) : Prop := ((i : ℤ) + 1 ≤ I ∧ I ≤ n) ∧ ¬ Bad n i I

theorem good_lvl {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {I : ℤ} (h : Good n i I) :
    Good n i (lvl n i I) :=
  ⟨lvl_range n i I h.1.1 h.1.2, fun hb => h.2 (bad_back hn i I hb)⟩

theorem good_down {n i : ℕ} {I : ℤ} (h : Good n (i + 1) I) : Good n i I := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  push_cast at h1
  exact ⟨⟨by omega, h2⟩, fun hb => h3 (Bad.up hb (by omega) h2)⟩

theorem bad_root (n : ℕ) : ∀ i : ℕ, i + 1 ≤ n → Bad n i n := by
  intro i
  induction i with
  | zero => intro _; exact Bad.root
  | succ i ih => intro hi; exact Bad.up (ih (by omega)) (by omega) le_rfl

/-- A point good at level `j + k` forces `2 ^ k` consecutive points good at level `j`. -/
theorem good_run (n : ℕ) : ∀ k j : ℕ, j + k < n → ∀ s : ℤ, Good n (j + k) s →
    ∃ P : ℤ, ∀ R : ℤ, P ≤ R → R < P + 2 ^ k → Good n j R := by
  intro k
  induction k with
  | zero =>
    intro j hj s hs
    refine ⟨s, fun R hR1 hR2 => ?_⟩
    rw [pow_zero] at hR2
    have : R = s := by omega
    subst this
    exact hs
  | succ k ih =>
    intro j hj s hs
    have hn : 1 ≤ n := by omega
    have e : j + (k + 1) = (j + 1) + k := by omega
    rw [e] at hs
    obtain ⟨P, hP⟩ := ih (j + 1) (by omega) s hs
    have hroot : ¬ Good n j n := fun hg => hg.2 (bad_root n j (by omega))
    -- both images of a point of the run are good at level `j`
    have hR : ∀ R : ℤ, P ≤ R → R < P + 2 ^ k →
        Good n j (lvl n j R) ∧ Good n j (lvl n (j + 1) R) :=
      fun R h1 h2 => ⟨good_lvl hn (good_down (hP R h1 h2)),
        good_down (good_lvl hn (hP R h1 h2))⟩
    -- no point of the run sits at the fold
    have hfold : ∀ R : ℤ, P ≤ R → R < P + 2 ^ k →
        2 * R ≤ (n : ℤ) + j - 1 ∨ (n : ℤ) + j + 3 ≤ 2 * R := by
      intro R h1 h2
      obtain ⟨g1, g2⟩ := hR R h1 h2
      by_contra hc
      have hc' : (n : ℤ) + j ≤ 2 * R ∧ 2 * R ≤ (n : ℤ) + j + 2 := by omega
      by_cases hc2 : 2 * R = (n : ℤ) + j + 2
      · apply hroot
        have : lvl n (j + 1) R = n := by unfold lvl; push_cast; split_ifs <;> omega
        rwa [this] at g2
      · apply hroot
        have : lvl n j R = n := by unfold lvl; split_ifs <;> omega
        rwa [this] at g1
    have e2 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [e2]
    have hw : (0 : ℤ) < 2 ^ k := by positivity
    generalize (2 : ℤ) ^ k = w at hP hR hfold hw ⊢
    by_cases hc : 2 * (P + w - 1) ≤ (n : ℤ) + j - 1
    · -- the run lies below the fold
      refine ⟨2 * P - j - 1, fun x hx1 hx2 => ?_⟩
      rcases Int.emod_two_eq_zero_or_one (x + j) with he | ho
      · have g := (hR ((x + j) / 2) (by omega) (by omega)).1
        have ex : lvl n j ((x + j) / 2) = x := by unfold lvl; split_ifs <;> omega
        rwa [ex] at g
      · have g := (hR ((x + j + 1) / 2) (by omega) (by omega)).2
        have ex : lvl n (j + 1) ((x + j + 1) / 2) = x := by
          unfold lvl; push_cast; split_ifs <;> omega
        rwa [ex] at g
    · -- the run lies above the fold
      have hup : (n : ℤ) + j + 3 ≤ 2 * P := by
        rcases hfold P le_rfl (by omega) with h | h
        · exfalso
          have := hfold (((n : ℤ) + j + 1) / 2) (by omega) (by omega)
          omega
        · exact h
      refine ⟨2 * n + 3 - 2 * P - 2 * w + j, fun x hx1 hx2 => ?_⟩
      rcases Int.emod_two_eq_zero_or_one (2 * n + 1 + j - x) with he | ho
      · have g := (hR ((2 * n + 1 + j - x) / 2) (by omega) (by omega)).1
        have ex : lvl n j ((2 * n + 1 + j - x) / 2) = x := by unfold lvl; split_ifs <;> omega
        rwa [ex] at g
      · have g := (hR ((2 * n + 2 + j - x) / 2) (by omega) (by omega)).2
        have ex : lvl n (j + 1) ((2 * n + 2 + j - x) / 2) = x := by
          unfold lvl; push_cast; split_ifs <;> omega
        rwa [ex] at g

/-- At a level `i ≤ n - 1` with `n - 1 < 2 ^ i`, every point of `[i + 1, n]` is bad. -/
theorem bad_of_large (n i : ℕ) (hi : i + 1 ≤ n) (hbig : n - 1 < 2 ^ i) (I : ℤ)
    (h1 : (i : ℤ) + 1 ≤ I) (h2 : I ≤ n) : Bad n i I := by
  by_contra hb
  have hrun := good_run n i 0 (by omega) I (by rw [Nat.zero_add]; exact ⟨⟨h1, h2⟩, hb⟩)
  obtain ⟨P, hP⟩ := hrun
  have hroot : ¬ Good n 0 n := fun hg => hg.2 Bad.root
  have hbig' : (n : ℤ) - 1 < 2 ^ i := by
    have : ((n - 1 : ℕ) : ℤ) < ((2 ^ i : ℕ) : ℤ) := by exact_mod_cast hbig
    push_cast at this
    omega
  have hw : (0 : ℤ) < 2 ^ i := by positivity
  generalize (2 : ℤ) ^ i = w at hP hbig' hw
  have hA := (hP P le_rfl (by omega)).1
  have hB := (hP (P + w - 1) (by omega) (by omega)).1
  have hC : ¬ (P ≤ (n : ℤ) ∧ (n : ℤ) < P + w) := fun ⟨u, v⟩ => hroot (hP _ u v)
  push_cast at hA hB
  omega

/-- **Per-site bound.** At the `n`-th return, every site `x ≥ 0` has at most
`log₂ (n - 1) + 1` unused exits (`cap n x - dep T x = n - x - dep T x`). -/
theorem site_deficit_log (n T : ℕ) (h : a n = some T) (x : ℤ) (hx : 0 ≤ x) :
    cap n x - (dep T x : ℤ) ≤ ((Nat.log 2 (n - 1) + 1 : ℕ) : ℤ) := by
  obtain ⟨hT, hd, -⟩ := a_spec h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold cap; push_cast; omega
  by_contra hcon
  push Not at hcon
  set L := Nat.log 2 (n - 1) + 1 with hL
  have hLc : (L : ℤ) < cap n x := by omega
  have hbig : n - 1 < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) (n - 1)
  have hLn : L + 1 ≤ n := by
    unfold cap at hLc
    omega
  have hb := bad_of_large n L hLn hbig ((n : ℤ) - x) (by unfold cap at hLc; omega) (by omega)
  have hu := used_of_bad hn hT hd hb
  rw [show (n : ℤ) - ((n : ℤ) - x) = x by ring] at hu
  have := hu.2.2
  omega

/-- The root has no unused exits. -/
theorem root_deficit (n T : ℕ) (h : a n = some T) : cap n 0 - (dep T 0 : ℤ) = 0 := by
  obtain ⟨-, hd, -⟩ := a_spec h
  unfold cap
  rw [hd]
  ring

/-- **Main bound.** `n (n + 1) / 2 ≤ a n + (n - 1) (log₂ (n - 1) + 1)`. -/
theorem return_time_log_lower_bound (n T : ℕ) (h : a n = some T) :
    n * (n + 1) / 2 ≤ T + (n - 1) * (Nat.log 2 (n - 1) + 1) := by
  classical
  obtain ⟨hT, hd, -⟩ := a_spec h
  set L := Nat.log 2 (n - 1) + 1 with hL
  have hsite : ∀ x ∈ Finset.Icc (0 : ℤ) (n : ℤ),
      max (cap n x) 0 - (dep T x : ℤ) ≤ if 1 ≤ x ∧ x ≤ (n : ℤ) - 1 then (L : ℤ) else 0 := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    have h1 := site_deficit_log n T h x hx.1
    have h2 := dep_le_cap n T x hd.le
    split_ifs with hc
    · unfold cap at h1 ⊢
      rw [max_eq_left (by omega)]
      exact h1
    · by_cases hx0 : x = 0
      · subst hx0
        have := root_deficit n T h
        unfold cap at this ⊢
        omega
      · unfold cap at h2 ⊢
        omega
  have hsum := Finset.sum_le_sum hsite
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_dep n T hd.le, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcap := sum_cap n
  have hcard : ((Finset.Icc (0 : ℤ) (n : ℤ)).filter
      (fun x => 1 ≤ x ∧ x ≤ (n : ℤ) - 1)).card = n - 1 := by
    have : (Finset.Icc (0 : ℤ) (n : ℤ)).filter (fun x => 1 ≤ x ∧ x ≤ (n : ℤ) - 1) =
        Finset.Icc (1 : ℤ) ((n : ℤ) - 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [this, Int.card_Icc]
    omega
  rw [hcard] at hsum
  have key : (n : ℤ) * (n + 1) ≤ 2 * T + 2 * (((n - 1 : ℕ) : ℤ) * L) := by
    linarith
  have key' : n * (n + 1) ≤ 2 * T + 2 * ((n - 1) * L) := by exact_mod_cast key
  omega

/-- The weaker form `n (n + 1) ≤ 2 a n + 2 n (log₂ n + 1)`. -/
theorem return_time_log_lower_bound' (n T : ℕ) (h : a n = some T) :
    n * (n + 1) ≤ 2 * T + 2 * n * (Nat.log 2 n + 1) := by
  have h1 := return_time_log_lower_bound n T h
  have h2 : Nat.log 2 (n - 1) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
  have h3 : (n - 1) * (Nat.log 2 (n - 1) + 1) ≤ n * (Nat.log 2 n + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : n * (n + 1) % 2 = 0 := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩ <;> subst hm <;> ring_nf <;> omega
  rw [mul_assoc]
  generalize n * (n + 1) = m at h1 h5
  generalize (n - 1) * (Nat.log 2 (n - 1) + 1) = A at h1 h3
  generalize n * (Nat.log 2 n + 1) = B at h3 ⊢
  omega

/-- Summary of existence: `a n` is defined, the walk is at `0` at that time, it left `0`
exactly `n` times before, and `a n ≤ n (n + 1) / 2`. -/
theorem a_exists (n : ℕ) :
    ∃ T, a n = some T ∧ T ≤ n * (n + 1) / 2 ∧ pos T = 0 ∧ dep T 0 = n := by
  obtain ⟨T, hT⟩ := a_isSome n
  obtain ⟨h1, h2, h3⟩ := a_spec hT
  exact ⟨T, hT, h3, h1, h2⟩

end OeisA401747

#print axioms OeisA401747.a_values
#print axioms OeisA401747.a_exists
#print axioms OeisA401747.used_of_bad
#print axioms OeisA401747.good_run
#print axioms OeisA401747.bad_of_large
#print axioms OeisA401747.site_deficit_log
#print axioms OeisA401747.return_time_log_lower_bound
#print axioms OeisA401747.return_time_log_lower_bound'
