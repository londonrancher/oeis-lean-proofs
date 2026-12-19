import OeisProofs.A399658.Sat

namespace OeisA399658

/-- Every departure number below `dep T y` was actually made at some earlier time. -/
theorem dep_step_exists (T : ℕ) (y : ℤ) (j : ℕ) (h : j < dep T y) :
    ∃ s, s < T ∧ pos s = y ∧ dep s y = j := by
  induction T with
  | zero => simp [dep_zero] at h
  | succ T ih =>
    have hs := dep_succ T y
    by_cases hj : j < dep T y
    · obtain ⟨s, h1, h2, h3⟩ := ih hj
      exact ⟨s, by omega, h2, h3⟩
    · by_cases hp : pos T = y
      · simp only [hp, ↓reduceIte] at hs
        exact ⟨T, by omega, hp, by omega⟩
      · simp only [hp, ↓reduceIte] at hs
        omega

/-- The site from which the exit with reverse index `i` lands on `x`. -/
def src (n : ℕ) (x : ℤ) (i : ℤ) : ℤ :=
  if (x + n + 1 - i) % 2 = 0 then (x + n + 1 - i) / 2 else (x - n + i) / 2

/-- A jump that lands on `x` with reverse index `i` starts at `src n x i`. -/
theorem pos_eq_src (n s : ℕ) : pos s = src n (pos (s + 1)) (ri n s) := by
  have e := pos_succ_ri n s
  unfold src
  split_ifs at e ⊢ <;> omega

/-- If the exit of `src n x i` with reverse index `i` was used, some jump lands on `x`
with reverse index `i`. -/
theorem slot_hit {n T : ℕ} (x i : ℤ) (hi : i < cap n x)
    (hused : cap n (src n x i) - i ≤ dep T (src n x i)) :
    ∃ s, s < T ∧ pos (s + 1) = x ∧ ri n s = i := by
  set y := src n x i with hy
  have hcy : i < cap n y := by
    rw [hy]; unfold src cap at *
    split_ifs at hi ⊢ <;> omega
  obtain ⟨s, hs, hps, hds⟩ := dep_step_exists T y (cap n y - 1 - i).toNat (by omega)
  refine ⟨s, hs, ?_, ?_⟩
  · have e := pos_succ_ri n s
    have hr : ri n s = i := by unfold ri; rw [hps, hds]; omega
    rw [hr, hps] at e
    rw [e, hy]
    unfold src cap at *
    split_ifs at hi hcy ⊢ <;> omega
  · unfold ri; rw [hps, hds]; omega

/-- If a jump made before time `T` lands on `x` with reverse index `i`, then the
corresponding exit of the source site was used. -/
theorem hit_used {n T s : ℕ} (hs : s < T) :
    cap n (src n (pos (s + 1)) (ri n s)) - ri n s ≤ dep T (src n (pos (s + 1)) (ri n s)) := by
  rw [← pos_eq_src]
  have h1 := dep_lt hs
  unfold ri
  omega

/-- Reverse indices on which some jump before time `T` lands on `x`. -/
def hitSet (n T : ℕ) (x : ℤ) : Finset ℕ :=
  ((Finset.range T).filter fun s => pos (s + 1) = x).image fun s => (ri n s).toNat

/-- Reverse indices below the cap on which no jump before time `T` lands on `x`. -/
def missSet (n T : ℕ) (x : ℤ) : Finset ℕ := Finset.range (cap n x).toNat \ hitSet n T x

/-- At the `n`-th return the number of missing indices at `x` is the deficit of `x`. -/
theorem card_missSet {n T : ℕ} (hT : pos T = 0) (hd : dep T 0 = n) (x : ℤ) :
    ((missSet n T x).card : ℤ) = max (cap n x) 0 - dep T x := by
  have hW : Within n T := within_of_dep_zero n T (by omega)
  have hsub : hitSet n T x ⊆ Finset.range (cap n x).toNat := by
    intro k hk
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
    exact ri_toNat_mapsTo n T x hW s hs
  have hcard : (hitSet n T x).card = arr T x :=
    Finset.card_image_of_injOn (ri_toNat_injOn n T x hW)
  have hle := Finset.card_le_card hsub
  unfold missSet
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_range] at *
  rw [hcard, arr_eq_dep_of_pos_zero hT] at *
  omega

/-- A missing index at `x` corresponds to an unused exit of its source site. -/
theorem miss_unused {n T : ℕ} (x : ℤ) (i : ℕ) (hi : i ∈ missSet n T x) :
    (dep T (src n x i) : ℤ) < cap n (src n x i) - i := by
  unfold missSet at hi
  rw [Finset.mem_sdiff, Finset.mem_range] at hi
  by_contra hcon
  obtain ⟨s, hs, hps, hrs⟩ := slot_hit (n := n) (T := T) x (i : ℤ) (by omega) (by omega)
  apply hi.2
  unfold hitSet
  rw [Finset.mem_image]
  refine ⟨s, ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hs, hps⟩
  · show (ri n s).toNat = i
    rw [hrs]; simp

/-- At a site that used all its exits, every incoming exit was used. -/
theorem sat_src_le {n T : ℕ} (hT : pos T = 0) (hd : dep T 0 = n) (z : ℤ)
    (hz : (dep T z : ℤ) = cap n z) (i : ℤ) (h0 : 0 ≤ i) (hi : i < cap n z) :
    cap n (src n z i) - i ≤ dep T (src n z i) := by
  have hW := within_of_dep_zero n T (by omega)
  have heq : (arr T z : ℤ) = cap n z := by rw [arr_eq_dep_of_pos_zero hT]; exact hz
  obtain ⟨s, hs, hpu, hri⟩ := arr_surj n T z hW heq i h0 hi
  have := hit_used (n := n) hs
  rw [hpu, hri] at this
  exact this

theorem exists_pow_between (k : ℕ) (hk : 1 ≤ k) : ∃ j, 2 * k + 1 ≤ 2 ^ j ∧ 2 ^ j ≤ 4 * k := by
  refine ⟨Nat.log 2 (2 * k) + 1, ?_, ?_⟩
  · have := Nat.lt_pow_succ_log_self (b := 2) (by omega) (2 * k)
    omega
  · have := Nat.pow_log_le_self 2 (x := 2 * k) (by omega)
    rw [pow_succ]; omega

/-- Left of the origin the deficit grows at most linearly: site `-k` has deficit at most
`2 k - 1`. -/
theorem ramp {n T : ℕ} (h : a n = some T) (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    cap n (-(k : ℤ)) - (dep T (-(k : ℤ)) : ℤ) ≤ 2 * k - 1 := by
  obtain ⟨hpos, hdep, -⟩ := a_spec h
  obtain ⟨j, hj1, hj2⟩ := exists_pow_between k hk
  have hj1' : (2 : ℤ) * k + 1 ≤ 2 ^ j := by exact_mod_cast hj1
  have hj2' : (2 : ℤ) ^ j ≤ 4 * k := by exact_mod_cast hj2
  have hcapk : cap n (-(k : ℤ)) = n - k := by unfold cap; split_ifs <;> omega
  rw [hcapk]
  by_cases hbig : 2 ^ j ≤ 2 * n
  · have hs := sat_pow hn hpos hdep j hbig
    have hbig' : (2 : ℤ) ^ j ≤ 2 * n := by exact_mod_cast hbig
    by_cases hidx : (2 : ℤ) ^ j - 1 - 2 * k < cap n ((n : ℤ) + 1 - 2 ^ j)
    · have hu := sat_src_le hpos hdep _ hs ((2 : ℤ) ^ j - 1 - 2 * k) (by omega) hidx
      have hsrc : src n ((n : ℤ) + 1 - 2 ^ j) ((2 : ℤ) ^ j - 1 - 2 * k) = -(k : ℤ) := by
        unfold src; split_ifs <;> omega
      rw [hsrc, hcapk] at hu
      omega
    · unfold cap at hidx
      split_ifs at hidx <;> omega
  · have hbig' : (2 : ℤ) * n < 2 ^ j := by
      have : 2 * n < 2 ^ j := by omega
      exact_mod_cast this
    omega

/-- Parity pigeonhole: a set of naturals whose members of one parity are below `A` and of
the other parity below `B` has at most `(A + 1) / 2 + (B + 1) / 2` members. -/
theorem card_parity_le (S : Finset ℕ) (c A B : ℕ) (hc : c < 2)
    (hA : ∀ i ∈ S, i % 2 = c → i < A) (hB : ∀ i ∈ S, i % 2 ≠ c → i < B) :
    S.card ≤ (A + 1) / 2 + (B + 1) / 2 := by
  have h1 : (S.filter fun i => i % 2 = c).card ≤ (Finset.range ((A + 1) / 2)).card := by
    apply Finset.card_le_card_of_injOn (fun i => i / 2)
    · intro i hi
      have hi := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
      have := hA i hi.1 hi.2
      show i / 2 ∈ (↑(Finset.range ((A + 1) / 2)) : Set ℕ)
      rw [Finset.mem_coe, Finset.mem_range]; omega
    · intro i hi i' hi' he
      have hi := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi')).2
      have he : i / 2 = i' / 2 := he
      show i = i'
      omega
  have h2 : (S.filter fun i => ¬ i % 2 = c).card ≤ (Finset.range ((B + 1) / 2)).card := by
    apply Finset.card_le_card_of_injOn (fun i => i / 2)
    · intro i hi
      have hi := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
      have := hB i hi.1 hi.2
      show i / 2 ∈ (↑(Finset.range ((B + 1) / 2)) : Set ℕ)
      rw [Finset.mem_coe, Finset.mem_range]; omega
    · intro i hi i' hi' he
      have hi := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi')).2
      have he : i / 2 = i' / 2 := he
      show i = i'
      omega
  rw [Finset.card_range] at h1 h2
  have h3 := Finset.card_filter_add_card_filter_not (s := S) (fun i => i % 2 = c)
  omega

/-- Missing indices are below the cap. -/
theorem miss_lt {n T : ℕ} (x : ℤ) (i : ℕ) (hi : i ∈ missSet n T x) : (i : ℤ) < cap n x := by
  unfold missSet at hi
  rw [Finset.mem_sdiff, Finset.mem_range] at hi
  omega

/-- A missing index of the parity served by sites right of the origin points at a site
`y > 0` that still has more than `i` unused exits. -/
theorem miss_P {n T : ℕ} (x : ℤ) (i : ℕ) (hi : i ∈ missSet n T x)
    (hp : (x + n + 1 - i) % 2 = 0) :
    0 < (x + n + 1 - i) / 2 ∧
      (dep T ((x + n + 1 - i) / 2) : ℤ) < n + 1 - (x + n + 1 - i) / 2 - i := by
  have hu := miss_unused x i hi
  have hlt := miss_lt x i hi
  have hs : src n x i = (x + n + 1 - i) / 2 := by unfold src; rw [ite_eq_left hp]
  rw [hs] at hu
  have hy : 0 < (x + n + 1 - i) / 2 := by
    unfold cap at hlt; split_ifs at hlt <;> omega
  refine ⟨hy, ?_⟩
  have hc : cap n ((x + n + 1 - i) / 2) = n + 1 - (x + n + 1 - i) / 2 := by
    unfold cap; rw [ite_eq_left hy]
  rw [hc] at hu; exact hu

/-- A missing index of the other parity is small: `2 i < n - x - 1`. -/
theorem miss_Q {n T : ℕ} (h : a n = some T) (hn : 1 ≤ n) (x : ℤ) (i : ℕ)
    (hi : i ∈ missSet n T x) (hp : ¬ (x + n + 1 - i) % 2 = 0) : 2 * (i : ℤ) < n - x - 1 := by
  obtain ⟨hpos, hdep, -⟩ := a_spec h
  have hu := miss_unused x i hi
  have hlt := miss_lt x i hi
  have hs : src n x i = (x - n + i) / 2 := by unfold src; rw [ite_eq_right hp]
  rw [hs] at hu
  have hk0 : 0 ≤ (n - x - i) / 2 := by unfold cap at hlt; split_ifs at hlt <;> omega
  have he : (x - n + i) / 2 = -(((n - x - i) / 2).toNat : ℤ) := by omega
  rw [he] at hu
  by_cases hz : ((n - x - i) / 2).toNat = 0
  · rw [hz] at hu
    have hc0 : cap n (-((0 : ℕ) : ℤ)) = n := by unfold cap; simp
    have hd0 : dep T (-((0 : ℕ) : ℤ)) = n := by simpa using hdep
    rw [hc0, hd0] at hu
    omega
  · have hr := ramp h hn ((n - x - i) / 2).toNat (by omega)
    omega

/-- Lemma G: a site's deficit is at most half the global bound plus a quarter of its
distance from the right end. -/
theorem lemG {n T : ℕ} (h : a n = some T) (hn : 1 ≤ n) (M : ℤ) (hM0 : 0 ≤ M)
    (hM : ∀ y, cap n y - (dep T y : ℤ) ≤ M) (x : ℤ) (hx : 1 ≤ cap n x) :
    4 * (cap n x - (dep T x : ℤ)) ≤ 2 * M + (n - x) + 4 := by
  obtain ⟨hpos, hdep, -⟩ := a_spec h
  have hcard := card_missSet hpos hdep x
  rw [max_eq_left (by omega)] at hcard
  have hxn : x ≤ n := by unfold cap at hx; split_ifs at hx <;> omega
  have hb := card_parity_le (missSet n T x) ((x + n + 1) % 2).toNat M.toNat
    ((n - x) / 2).toNat (by omega) ?_ ?_
  · omega
  · intro i hi hpar
    have hp : (x + n + 1 - i) % 2 = 0 := by omega
    obtain ⟨hy, hd⟩ := miss_P x i hi hp
    have hMy := hM ((x + n + 1 - i) / 2)
    have hc : cap n ((x + n + 1 - i) / 2) = n + 1 - (x + n + 1 - i) / 2 := by
      unfold cap; rw [ite_eq_left hy]
    rw [hc] at hMy
    omega
  · intro i hi hpar
    have hp : ¬ (x + n + 1 - i) % 2 = 0 := by omega
    have := miss_Q h hn x i hi hp
    omega

/-- Chain step: a site whose deficit exceeds half the global bound points at a site
right of the origin, twice as close to the right end, whose deficit is nearly as large. -/
theorem chain_step {n T : ℕ} (h : a n = some T) (M : ℤ)
    (hM : ∀ y, cap n y - (dep T y : ℤ) ≤ M) (x : ℤ) (hx : 1 ≤ cap n x)
    (hbig : M + 3 ≤ 2 * (cap n x - (dep T x : ℤ))) :
    ∃ y, 1 ≤ cap n y ∧ 2 * (cap n x - (dep T x : ℤ)) - M - 2 ≤ cap n y - (dep T y : ℤ) ∧
      2 * ((n : ℤ) + 1 - y) ≤ (n + 1 - x) + M - 1 := by
  obtain ⟨hpos, hdep, -⟩ := a_spec h
  have hcard := card_missSet hpos hdep x
  rw [max_eq_left (by omega)] at hcard
  have hMx := hM x
  by_contra hcon
  have hb := card_parity_le (missSet n T x) ((x + n + 1) % 2).toNat
    (2 * (cap n x - (dep T x : ℤ)) - M - 3).toNat M.toNat (by omega) ?_ ?_
  · omega
  · intro i hi hpar
    by_contra hge
    have hp : (x + n + 1 - i) % 2 = 0 := by omega
    obtain ⟨hy, hd⟩ := miss_P x i hi hp
    have hMy := hM ((x + n + 1 - i) / 2)
    have hc : cap n ((x + n + 1 - i) / 2) = n + 1 - (x + n + 1 - i) / 2 := by
      unfold cap; rw [ite_eq_left hy]
    apply hcon
    refine ⟨(x + n + 1 - i) / 2, ?_, ?_, ?_⟩
    · rw [hc]; omega
    · rw [hc]; omega
    · rw [hc] at hMy; omega
  · intro i hi _
    have hu := miss_unused x i hi
    have := hM (src n x i)
    omega

/-- Iterating the chain step `k` times. -/
theorem chain {n T : ℕ} (h : a n = some T) (M : ℤ)
    (hM : ∀ y, cap n y - (dep T y : ℤ) ≤ M) (x0 : ℤ) (hx0 : 1 ≤ cap n x0)
    (hx0M : cap n x0 - (dep T x0 : ℤ) = M) (k : ℕ) (hk : k = 0 ∨ (2 : ℤ) ^ (k + 1) ≤ M + 1) :
    ∃ x, 1 ≤ cap n x ∧ M + 2 ≤ cap n x - (dep T x : ℤ) + 2 ^ (k + 1) ∧
      2 ^ k * ((n : ℤ) + 1 - x - M + 1) ≤ 2 * n + 1 - M := by
  induction k with
  | zero =>
    refine ⟨x0, hx0, by rw [hx0M]; norm_num, ?_⟩
    have : -(n : ℤ) + 1 ≤ x0 := by unfold cap at hx0; split_ifs at hx0 <;> omega
    simp only [pow_zero, one_mul]; omega
  | succ k ih =>
    have hk' : (2 : ℤ) ^ (k + 1 + 1) ≤ M + 1 := by
      rcases hk with hk | hk
      · omega
      · exact hk
    have hpos2 : (0 : ℤ) < 2 ^ k := by positivity
    obtain ⟨x, hx, hU, hR⟩ := ih (by right; omega)
    obtain ⟨y, hy, hUy, hRy⟩ := chain_step h M hM x hx (by omega)
    refine ⟨y, hy, by omega, ?_⟩
    have hstep : 2 * ((n : ℤ) + 1 - y - M + 1) ≤ (n + 1 - x - M + 1) := by omega
    calc (2 : ℤ) ^ (k + 1) * ((n : ℤ) + 1 - y - M + 1)
        = 2 ^ k * (2 * ((n : ℤ) + 1 - y - M + 1)) := by ring
      _ ≤ 2 ^ k * ((n : ℤ) + 1 - x - M + 1) := mul_le_mul_of_nonneg_left hstep hpos2.le
      _ ≤ 2 * n + 1 - M := hR

/-- The inequality linking the global deficit bound `M` to `n`, for every `k`. -/
theorem key_ineq {n T : ℕ} (h : a n = some T) (hn : 1 ≤ n) (M : ℤ) (hM1 : 1 ≤ M)
    (hMn : M ≤ n) (hM : ∀ y, cap n y - (dep T y : ℤ) ≤ M) (x0 : ℤ) (hx0 : 1 ≤ cap n x0)
    (hx0M : cap n x0 - (dep T x0 : ℤ) = M) (k : ℕ) :
    2 ^ k * (M + 6 - 2 ^ (k + 3)) ≤ 2 * (n : ℤ) + 1 - M := by
  have hpos2 : (0 : ℤ) < 2 ^ k := by positivity
  have h8 : (2 : ℤ) ^ (k + 3) = 8 * 2 ^ k := by ring
  rw [h8]
  by_cases hk : k = 0 ∨ (2 : ℤ) ^ (k + 1) ≤ M + 1
  · obtain ⟨x, hx, hU, hR⟩ := chain h M hM x0 hx0 hx0M k hk
    have hG := lemG h hn M (by omega) hM x hx
    have hle : M + 6 - 8 * 2 ^ k ≤ (n : ℤ) + 1 - x - M + 1 := by omega
    calc (2 : ℤ) ^ k * (M + 6 - 8 * 2 ^ k)
        ≤ 2 ^ k * ((n : ℤ) + 1 - x - M + 1) := mul_le_mul_of_nonneg_left hle hpos2.le
      _ ≤ 2 * (n : ℤ) + 1 - M := hR
  · have hk2 : M + 1 < (2 : ℤ) ^ (k + 1) := by
      by_contra hc
      exact hk (Or.inr (by omega))
    have hle : M + 6 - 8 * (2 : ℤ) ^ k ≤ 0 := by omega
    calc (2 : ℤ) ^ k * (M + 6 - 8 * 2 ^ k) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hpos2.le hle
      _ ≤ 2 * (n : ℤ) + 1 - M := by omega

/-- Arithmetic: the family of inequalities forces `(M + 6)² ≤ 72 n`. -/
theorem M_sq {n : ℕ} (hn : 2 ≤ n) (M : ℤ) (hM1 : 1 ≤ M)
    (hkey : ∀ k : ℕ, 2 ^ k * (M + 6 - 2 ^ (k + 3)) ≤ 2 * (n : ℤ) + 1 - M) :
    (M + 6) ^ 2 ≤ 72 * n := by
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 2 * 4 ^ k ≤ n ∧ n < 8 * 4 ^ k := by
    refine ⟨Nat.log 4 (n / 2), ?_, ?_⟩
    · have := Nat.pow_log_le_self 4 (x := n / 2) (by omega)
      omega
    · have : n / 2 < 4 ^ (Nat.log 4 (n / 2) + 1) := Nat.lt_pow_succ_log_self (by omega) _
      rw [pow_succ] at this
      omega
  have h := hkey k
  have h4 : (4 : ℤ) ^ k = ((2 : ℤ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h8 : (2 : ℤ) ^ (k + 3) = 8 * 2 ^ k := by ring
  have hk1' : 2 * ((2 : ℤ) ^ k) ^ 2 ≤ (n : ℤ) := by rw [← h4]; exact_mod_cast hk1
  have hk2' : (n : ℤ) < 8 * ((2 : ℤ) ^ k) ^ 2 := by rw [← h4]; exact_mod_cast hk2
  rw [h8] at h
  have hKpos : (0 : ℤ) < 2 ^ k := by positivity
  generalize (2 : ℤ) ^ k = K at *
  have h1 : K * (M + 6) ≤ 2 * n + 8 * K ^ 2 := by nlinarith
  have h2 : ((n : ℤ) - 2 * K ^ 2) * (n - 8 * K ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h3 : (K * (M + 6)) ^ 2 ≤ (2 * n + 8 * K ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h4' : (2 * (n : ℤ) + 8 * K ^ 2) ^ 2 ≤ 72 * n * K ^ 2 := by nlinarith
  have h5 : K ^ 2 * (M + 6) ^ 2 ≤ K ^ 2 * (72 * n) := by
    calc K ^ 2 * (M + 6) ^ 2 = (K * (M + 6)) ^ 2 := by ring
      _ ≤ (2 * n + 8 * K ^ 2) ^ 2 := h3
      _ ≤ 72 * n * K ^ 2 := h4'
      _ = K ^ 2 * (72 * n) := by ring
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- At the `n`-th return every site's deficit `M` satisfies `(M + 6)² ≤ 72 n`. -/
theorem deficit_bound {n T : ℕ} (h : a n = some T) (hn : 1 ≤ n) :
    ∃ M : ℤ, 0 ≤ M ∧ (M + 6) ^ 2 ≤ 72 * n ∧ ∀ y, cap n y - (dep T y : ℤ) ≤ M := by
  obtain ⟨hpos, hdep, -⟩ := a_spec h
  have hc0 : cap n 0 = n := by unfold cap; simp
  have hne : (Finset.Icc (-(n : ℤ)) n).Nonempty := ⟨0, by rw [Finset.mem_Icc]; omega⟩
  obtain ⟨x0, hx0mem, hx0max⟩ :=
    Finset.exists_max_image (Finset.Icc (-(n : ℤ)) n) (fun x => cap n x - (dep T x : ℤ)) hne
  have hM0 : 0 ≤ cap n x0 - (dep T x0 : ℤ) := by
    have := hx0max 0 (by rw [Finset.mem_Icc]; omega)
    simp only [hc0, hdep] at this
    omega
  have hM : ∀ y, cap n y - (dep T y : ℤ) ≤ cap n x0 - (dep T x0 : ℤ) := by
    intro y
    by_cases hy : y ∈ Finset.Icc (-(n : ℤ)) n
    · exact hx0max y hy
    · rw [Finset.mem_Icc] at hy
      have : cap n y ≤ 0 := by unfold cap; split_ifs <;> omega
      omega
  have hMn : cap n x0 - (dep T x0 : ℤ) ≤ n := by
    have : cap n x0 ≤ n := by unfold cap; split_ifs <;> omega
    omega
  generalize hMdef : cap n x0 - (dep T x0 : ℤ) = M at *
  refine ⟨M, hM0, ?_, hM⟩
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  rcases eq_or_lt_of_le hM0 with hz | hz
  · rw [← hz]; norm_num; linarith
  · rcases Nat.lt_or_ge n 2 with h2 | h2
    · have hn1 : (n : ℤ) = 1 := by omega
      have hM1 : M = 1 := by omega
      rw [hM1, hn1]; norm_num
    · have hx0 : 1 ≤ cap n x0 := by omega
      exact M_sq h2 M (by omega) (fun k => key_ineq h hn M (by omega) hMn hM x0 hx0 hMdef k)

/-- The total shortfall `n (n + 1) - a(n)` is at most `2 n M` with `(M + 6)² ≤ 72 n`. -/
theorem total_sqrt {n T : ℕ} (h : a n = some T) (hn : 1 ≤ n) :
    ∃ M : ℤ, 0 ≤ M ∧ (M + 6) ^ 2 ≤ 72 * n ∧ (n : ℤ) * (n + 1) - T ≤ 2 * n * M := by
  obtain ⟨M, hM0, hMsq, hM⟩ := deficit_bound h hn
  obtain ⟨hpos, hdep, -⟩ := a_spec h
  refine ⟨M, hM0, hMsq, ?_⟩
  have hsc := sum_cap n
  have hsd := sum_dep n T (by omega)
  have hsdZ : ∑ x ∈ Finset.Icc (-(n : ℤ)) n, (dep T x : ℤ) = T := by
    rw [← Nat.cast_sum, hsd]
  have hdiff : (n : ℤ) * (n + 1) - T
      = ∑ x ∈ Finset.Icc (-(n : ℤ)) n, (max (cap n x) 0 - (dep T x : ℤ)) := by
    rw [Finset.sum_sub_distrib, hsc, hsdZ]
  rw [hdiff]
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := by rw [Finset.mem_Icc]; omega
  have hmn : (-(n : ℤ)) ∈ (Finset.Icc (-(n : ℤ)) n).erase 0 := by
    rw [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hmn]
  have hc0 : cap n 0 = n := by unfold cap; simp
  have hcn : cap n (-(n : ℤ)) = 0 := by unfold cap; split_ifs <;> omega
  have hcard : (((Finset.Icc (-(n : ℤ)) n).erase 0).erase (-(n : ℤ))).card = 2 * n - 1 := by
    rw [Finset.card_erase_of_mem hmn, Finset.card_erase_of_mem h0, Int.card_Icc]; omega
  have hle : ∑ x ∈ ((Finset.Icc (-(n : ℤ)) n).erase 0).erase (-(n : ℤ)),
      (max (cap n x) 0 - (dep T x : ℤ))
        ≤ (((Finset.Icc (-(n : ℤ)) n).erase 0).erase (-(n : ℤ))).card • M := by
    apply Finset.sum_le_card_nsmul
    intro x _
    have := hM x
    rcases le_total (cap n x) 0 with hc | hc
    · rw [max_eq_right hc]; omega
    · rw [max_eq_left hc]; exact this
  rw [hcard, nsmul_eq_mul] at hle
  have hcast : ((2 * n - 1 : ℕ) : ℤ) = 2 * n - 1 := by omega
  rw [hcast] at hle
  rw [hc0, hcn, hdep]
  have e1 : max (n : ℤ) 0 - (n : ℤ) = 0 := by omega
  have e2 : max (0 : ℤ) 0 - (dep T (-(n : ℤ)) : ℤ) ≤ 0 := by omega
  nlinarith

/-- **Square-root error term.** The `n`-th return time satisfies
`(n (n + 1) - a(n))² ≤ 288 n³`, that is `a(n) ≥ n (n + 1) - 12 √2 · n^{3/2}`. -/
theorem return_time_sqrt_lower_bound :
    ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, a n = some t ∧ t ≤ n * (n + 1) ∧
      (n * (n + 1) - t) ^ 2 ≤ 288 * n ^ 3 := by
  intro n hn
  obtain ⟨t, ht⟩ := a_isSome n
  obtain ⟨M, hM0, hMsq, hD⟩ := total_sqrt ht hn
  have hle := (a_spec ht).2.2
  refine ⟨t, ht, hle, ?_⟩
  have hleZ : (t : ℤ) ≤ (n : ℤ) * (n + 1) := by exact_mod_cast hle
  have hD0 : (0 : ℤ) ≤ (n : ℤ) * (n + 1) - t := by linarith
  have h1 : ((n : ℤ) * (n + 1) - t) ^ 2 ≤ (2 * n * M) ^ 2 := pow_le_pow_left₀ hD0 hD 2
  have h2 : M ^ 2 ≤ 72 * n := by nlinarith
  have hfin : ((n : ℤ) * (n + 1) - t) ^ 2 ≤ 288 * (n : ℤ) ^ 3 := by
    calc ((n : ℤ) * (n + 1) - t) ^ 2 ≤ (2 * (n : ℤ) * M) ^ 2 := h1
      _ = 4 * (n : ℤ) ^ 2 * M ^ 2 := by ring
      _ ≤ 4 * (n : ℤ) ^ 2 * (72 * n) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 288 * (n : ℤ) ^ 3 := by ring
  have hcast : (((n * (n + 1) - t : ℕ)) : ℤ) = (n : ℤ) * (n + 1) - t := by
    rw [Nat.cast_sub hle]; push_cast; ring
  have : (((n * (n + 1) - t) ^ 2 : ℕ) : ℤ) ≤ ((288 * n ^ 3 : ℕ) : ℤ) := by
    rw [Nat.cast_pow, hcast]; push_cast; exact hfin
  exact_mod_cast this

/-- The same bound in the shape of the open statement: `n² ≤ a(n) + 17 n (⌊√n⌋ + 1)`. -/
theorem return_time_sqrt_lower_bound' :
    ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, a n = some t ∧ n ^ 2 ≤ t + 17 * n * (Nat.sqrt n + 1) := by
  intro n hn
  obtain ⟨t, ht⟩ := a_isSome n
  obtain ⟨M, hM0, hMsq, hD⟩ := total_sqrt ht hn
  refine ⟨t, ht, ?_⟩
  have hs : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hsZ : (n : ℤ) < ((Nat.sqrt n : ℤ) + 1) ^ 2 := by exact_mod_cast hs
  have hs0 : (0 : ℤ) ≤ (Nat.sqrt n : ℤ) := by positivity
  have hM2 : 2 * M + 12 < 17 * ((Nat.sqrt n : ℤ) + 1) := by
    by_contra hc
    rw [not_lt] at hc
    have hsq : (17 * ((Nat.sqrt n : ℤ) + 1)) ^ 2 ≤ (2 * M + 12) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hc 2
    nlinarith
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hfin : (n : ℤ) ^ 2 ≤ t + 17 * n * ((Nat.sqrt n : ℤ) + 1) := by nlinarith
  exact_mod_cast hfin

end OeisA399658
