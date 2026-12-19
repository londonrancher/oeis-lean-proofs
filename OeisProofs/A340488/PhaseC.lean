import OeisProofs.A340488.Block

/-!
# OEIS A340488: phase C of a block, and the block theorem

Phase C of block `k + 1` starts at `o` when both halves `o ^^^ [0, 2 ^ k)` and
`o ^^^ 2 ^ k ^^^ [0, 2 ^ k)` carry the profile `Cp k` (plus one departure at `o` and
`o ^^^ 2 ^ k`), and ends at `o` with the profile `Cp (k + 1)`.
-/

namespace OeisA340488

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem phaseC_zero : PhaseC 0 := by
  intro o T hp hd
  have e : ∀ w, w < 2 ^ (0 + 1) → dep T (o ^^^ w) = 2 := by
    intro w hw
    obtain ⟨h, y, hy, rfl⟩ := exists_hb_xor hw
    obtain rfl : y = 0 := by simpa using hy
    rw [hd h 0 hy]; simp [Cp]
  refine ⟨by simpa [lenC] using hp, ?_, ?_, ?_⟩
  · intro w hw
    rw [show lenC 0 = 0 from rfl, Nat.add_zero, e w hw]
    simp [Cp]
  · intro m hm; simp [lenC] at hm
  · intro m hm _ w hw
    obtain rfl : m = 0 := by simpa [lenC] using hm
    rw [Nat.add_zero, e w hw]
    have := e 0 (by norm_num)
    rw [Nat.xor_zero] at this
    rw [this]

/-- One step inside the block of `o`, in relative coordinates. -/
theorem rel_step {t o u : ℕ} (hp : pos t = o ^^^ u) (w : ℕ) :
    dep (t + 1) (o ^^^ w) = dep t (o ^^^ w) + if u = w then 1 else 0 := by
  rw [dep_succ, hp]
  congr 1
  by_cases h : u = w
  · subst h; simp
  · have : o ^^^ u ≠ o ^^^ w := fun e => h (xor_right_inj' e)
    simp [h, this]

theorem rel_pos {t o u : ℕ} (hp : pos t = o ^^^ u) :
    pos (t + 1) = o ^^^ (u ^^^ dep t (o ^^^ u)) := by
  rw [pos_succ, hp, Nat.xor_assoc]

theorem phaseC_one : PhaseC 1 := by
  intro o T hp hd
  have d0 : ∀ w, w < 4 → dep T (o ^^^ w) = if w % 2 = 0 then 3 else 2 := by
    intro w hw
    interval_cases w
    · have := hd false 0 (by norm_num); simpa [Cp] using this
    · have := hd false 1 (by norm_num); simpa [Cp] using this
    · have := hd true 0 (by norm_num); simpa [Cp] using this
    · have := hd true 1 (by norm_num)
      simp [Cp] at this
      simpa using this
  have q0 : pos T = o ^^^ 0 := by rw [Nat.xor_zero]; exact hp
  have q1 : pos (T + 1) = o ^^^ 3 := by
    rw [rel_pos q0, d0 0 (by norm_num)]; rfl
  have q2 : pos (T + 2) = o ^^^ 1 := by
    rw [show T + 2 = T + 1 + 1 by ring, rel_pos q1, rel_step q0, d0 3 (by norm_num)]; rfl
  have q3 : pos (T + 3) = o ^^^ 3 := by
    rw [show T + 3 = T + 2 + 1 by ring, rel_pos q2, show T + 2 = T + 1 + 1 by ring,
      rel_step q1, rel_step q0, d0 1 (by norm_num)]; rfl
  have q4 : pos (T + 4) = o := by
    rw [show T + 4 = T + 3 + 1 by ring, rel_pos q3, show T + 3 = T + 2 + 1 by ring,
      rel_step q2, show T + 2 = T + 1 + 1 by ring, rel_step q1, rel_step q0,
      d0 3 (by norm_num)]
    simp
  have d4 : ∀ w, w < 4 → dep (T + 4) (o ^^^ w) = Cp 2 w := by
    intro w hw
    rw [show T + 4 = T + 3 + 1 by ring, rel_step q3, show T + 3 = T + 2 + 1 by ring,
      rel_step q2, show T + 2 = T + 1 + 1 by ring, rel_step q1, rel_step q0, d0 w hw]
    interval_cases w <;> simp [Cp]
  refine ⟨by simpa [lenC] using q4, fun w hw => d4 w (by simpa using hw), ?_, ?_⟩
  · intro m hm
    simp only [lenC] at hm
    interval_cases m
    · rw [Nat.add_zero, hp, Nat.xor_self]; norm_num
    · rw [q1, xor_xor_cancel_right']; norm_num
    · rw [q2, xor_xor_cancel_right']; norm_num
    · rw [q3, xor_xor_cancel_right']; norm_num
  · intro m hm hpm w hw
    simp only [lenC] at hm
    have hw4 : w < 4 := by simpa using hw
    interval_cases m
    · rw [Nat.add_zero, d0 w hw4]
      have := d0 0 (by norm_num); rw [Nat.xor_zero] at this; rw [this]
      split_ifs <;> omega
    · exfalso; rw [q1] at hpm
      have := xor_right_inj' (hpm.trans (Nat.xor_zero o).symm); omega
    · exfalso; rw [q2] at hpm
      have := xor_right_inj' (hpm.trans (Nat.xor_zero o).symm); omega
    · exfalso; rw [q3] at hpm
      have := xor_right_inj' (hpm.trans (Nat.xor_zero o).symm); omega
    · rw [d4 w hw4]
      have := d4 0 (by norm_num); rw [Nat.xor_zero] at this; rw [this]
      have := Cp_le 2 w (by simpa using hw4)
      simp [Cp_zero]
      simpa using this

/-! ## Phase C for `k = j + 2` -/

/-- The frame of block `j + 3`: `o ^^^ w` with `w = (b, a, x)` in binary. -/
def bφ (o j : ℕ) (a b : Bool) (x : ℕ) : ℕ := o ^^^ (hb b (j + 2) ^^^ (hb a (j + 1) ^^^ x))

theorem bφ_zero (o j : ℕ) : bφ o j false false 0 = o := by simp [bφ]

theorem bφ_frame (o j : ℕ) : Frame (bφ o j) (2 ^ (j + 1)) (j + 1) where
  move1 a b x d hx hd := by
    unfold bφ
    rw [two_pow_add_eq_xor hd, ← hb_xor_two_pow a (j + 1)]
    xor_ac
  move2 a b x d hx hd := by
    unfold bφ
    have hd' : d < 2 ^ (j + 2) := by
      have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
      omega
    rw [show 2 ^ (j + 1) + 2 ^ (j + 1) + d = 2 ^ (j + 2) + d by ring, two_pow_add_eq_xor hd',
      ← hb_xor_two_pow b (j + 2)]
    xor_ac
  inj a b x a' b' x' hx hx' h := by
    unfold bφ at h
    have h1 := xor_right_inj' h
    obtain ⟨rfl, h2⟩ := hb_xor_inj (hb_xor_lt a hx) (hb_xor_lt a' hx') h1
    obtain ⟨rfl, rfl⟩ := hb_xor_inj hx hx' h2
    exact ⟨rfl, rfl, rfl⟩

theorem bφ_surj (o j w : ℕ) (hw : w < 2 ^ (j + 3)) :
    ∃ a b x, x < 2 ^ (j + 1) ∧ o ^^^ w = bφ o j a b x := by
  obtain ⟨b, z, hz, rfl⟩ := exists_hb_xor (n := j + 2) hw
  obtain ⟨a, x, hx, rfl⟩ := exists_hb_xor (n := j + 1) hz
  exact ⟨a, b, x, hx, rfl⟩

theorem bφ_xor_lt (o j : ℕ) (a b : Bool) {x : ℕ} (hx : x < 2 ^ (j + 1)) :
    bφ o j a b x ^^^ o < 2 ^ (j + 3) := by
  unfold bφ
  rw [xor_xor_cancel_right']
  exact hb_xor_lt b (hb_xor_lt a hx)

/-- The frame of the second series of phase C. -/
theorem bφ2_frame (o j : ℕ) :
    Frame (fun a b x => bφ o j b (a ^^ b) x) (2 ^ (j + 2)) (j + 1) where
  move1 a b x d hx hd := by
    show bφ o j b (a ^^ b) x ^^^ (2 ^ (j + 2) + d) = bφ o j b ((!a) ^^ b) (x ^^^ d)
    unfold bφ
    have hd' : d < 2 ^ (j + 2) := by
      have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
      omega
    rw [two_pow_add_eq_xor hd', show ((!a) ^^ b) = !(a ^^ b) by cases a <;> cases b <;> rfl,
      ← hb_xor_two_pow (a ^^ b) (j + 2)]
    xor_ac
  move2 a b x d hx hd := by
    show bφ o j b (a ^^ b) x ^^^ (2 ^ (j + 2) + 2 ^ (j + 1) + d) = bφ o j (!b) (a ^^ !b) (x ^^^ d)
    unfold bφ
    have h1 : 2 ^ (j + 1) < 2 ^ (j + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [Nat.add_assoc, two_pow_add_eq_xor hd,
      two_pow_add_eq_xor (show 2 ^ (j + 1) ^^^ d < 2 ^ (j + 2) from two_pow_xor_lt hd),
      show (a ^^ !b) = !(a ^^ b) by cases a <;> cases b <;> rfl,
      ← hb_xor_two_pow (a ^^ b) (j + 2), ← hb_xor_two_pow b (j + 1)]
    xor_ac
  inj a b x a' b' x' hx hx' h := by
    obtain ⟨rfl, h2, rfl⟩ := (bφ_frame o j).inj _ _ _ _ _ _ hx hx' h
    refine ⟨?_, rfl, rfl⟩
    cases a <;> cases a' <;> cases b <;> simp_all

theorem rho_succ_self (τ : ℕ) (a b : Bool) (y : ℕ) (hy : y < 2 ^ τ) :
    rho (τ + 1) a b (hb a τ ^^^ y) =
      Cp (τ + 1) (hb a τ ^^^ y) + if hb a τ ^^^ y = 0 then 1 else 0 := by
  rw [hb_xor_eq_add a hy]
  cases a
  · simp [rho, show ¬ 2 ^ τ ≤ y by omega]
  · simp [rho]

theorem phaseC_succ2 (j : ℕ) : PhaseC (j + 2) := by
  intro o T hp hd
  have hP := two_pow_pos' j
  have hP1 := two_pow_pos' (j + 1)
  have hF := bφ_frame o j
  have hs := bφ_zero o j
  have hne_o : ∀ a b x, x < 2 ^ (j + 1) → ¬(a = false ∧ b = false ∧ x = 0) →
      o ≠ bφ o j a b x := fun a b x hx h => by
    have := hF.ne (a := false) (b := false) (x := 0) (a' := a) (b' := b) (x' := x) hP1 hx
      (by rintro ⟨rfl, rfl, rfl⟩; exact h ⟨rfl, rfl, rfl⟩)
    rwa [hs] at this
  -- the first series of type `j + 1`
  have pre1 : ∀ a b x, x < 2 ^ (j + 1) → dep T (bφ o j a b x) = 2 ^ (j + 1) + rho (j + 1) a b x := by
    intro a b x hx
    unfold bφ
    rw [hd b _ (hb_xor_lt a hx), ← rho_succ_self (j + 1) a b x hx, rho_hb (j + 1) a b x hx]
  obtain ⟨p1, d1, r1, S1⟩ := R_spec (j + 1) (bφ o j) (2 ^ (j + 1)) T hF (by rw [hs]; exact hp) pre1
  rw [hs] at p1 S1
  have ds1 : dep (T + lenR (j + 1)) o = 2 ^ (j + 1) + 2 ^ (j + 2) := by
    have := d1 false false 0 hP1
    rw [hs] at this
    rw [this]; simp [dR, Cp_zero]
  have h12 : (2 : ℕ) ^ (j + 1) < 2 ^ (j + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have pm : pos (T + lenR (j + 1) + 1) = bφ o j true true 0 := by
    rw [pos_succ, p1, ds1, Nat.add_comm, two_pow_add_eq_xor h12]
    unfold bφ; simp
  -- the middle excursion of type `j`
  have exitM : bφ o j true (!(false ^^ false)) (hb false j ^^^ 0) ^^^
      (2 ^ (j + 1) + 2 ^ (j + 1) + 2 ^ (j + 1)) = o := by
    rw [show 2 ^ (j + 1) + 2 ^ (j + 1) + 2 ^ (j + 1) = 2 ^ (j + 2) + 2 ^ (j + 1) by ring,
      two_pow_add_eq_xor h12]
    unfold bφ; simp only [Bool.xor_false, Bool.not_false, hb_true, hb_false, Nat.xor_zero]
    xor_ac
  have preM : ∀ a b x, x < 2 ^ j → dep (T + lenR (j + 1) + 1)
      (bφ o j true (!(a ^^ b)) (hb b j ^^^ x)) = 2 ^ (j + 1) + 2 ^ (j + 1) := by
    intro a b x hx
    rw [dep_succ, p1, d1 true _ _ (hb_xor_lt b hx)]
    have : o ≠ bφ o j true (!(a ^^ b)) (hb b j ^^^ x) := hne_o _ _ _ (hb_xor_lt b hx) (by simp)
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' this)]
    simp [dR]
  obtain ⟨p2, d2, r2⟩ := I_spec j (fun a b x => bφ o j true (!(a ^^ b)) (hb b j ^^^ x))
    (2 ^ (j + 1) + 2 ^ (j + 1)) o (T + lenR (j + 1) + 1) (frame_mid hF) exitM
    (by simpa using pm) preM
  have d2' : ∀ a b x, x < 2 ^ j → dep (T + lenR (j + 1) + 1 + lenI j)
      (bφ o j true (!(a ^^ b)) (hb b j ^^^ x)) = 2 ^ (j + 1) + 2 ^ (j + 1) + dI j a b x := d2
  have r2' : ∀ n, n < lenI j → ∃ a b x, x < 2 ^ j ∧
      pos (T + lenR (j + 1) + 1 + n) = bφ o j true (!(a ^^ b)) (hb b j ^^^ x) := r2
  -- the second series of type `j + 1`
  have pre2 : ∀ a b x, x < 2 ^ (j + 1) → dep (T + lenR (j + 1) + 1 + lenI j)
      (bφ o j b (a ^^ b) x) = 2 ^ (j + 2) + rho (j + 1) a b x := by
    intro a b x hx
    cases b
    · simp only [Bool.xor_false]
      have notin : ∀ (a' b' : Bool) (x' : ℕ), x' < 2 ^ j →
          bφ o j true (!(a' ^^ b')) (hb b' j ^^^ x') ≠ bφ o j false a x :=
        fun a' b' x' hx' => hF.ne (a := true) (b := !(a' ^^ b')) (x := hb b' j ^^^ x')
          (a' := false) (b' := a) (x' := x) (hb_xor_lt _ hx') hx (by simp)
      rw [frozen r2' notin, dep_succ, p1, d1 false a x hx]
      have hind : (if o = bφ o j false a x then 1 else 0) = (if a = false ∧ x = 0 then 1 else 0) := by
        by_cases h : a = false ∧ x = 0
        · obtain ⟨rfl, rfl⟩ := h; simp [hs]
        · have : o ≠ bφ o j false a x := hne_o _ _ _ hx (by simpa using h)
          rw [ite_eq_right_iff.mpr (fun h' => absurd h' this),
            ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      rw [hind]
      have := dR_rho (j + 1) a false x hx
      omega
    · simp only [Bool.xor_true]
      obtain ⟨h, y, hy, rfl⟩ := exists_hb_xor hx
      have := d2' (a ^^ h) h y hy
      rw [xor_bool_cancel] at this
      rw [this, dI_eq_rho j a h true y hy]
      ring
  obtain ⟨p3, d3, r3, S3⟩ := R_spec (j + 1) (fun a b x => bφ o j b (a ^^ b) x) (2 ^ (j + 2))
    (T + lenR (j + 1) + 1 + lenI j) (bφ2_frame o j) (by simpa [hs] using p2) pre2
  have p3' : pos (T + lenR (j + 1) + 1 + lenI j + lenR (j + 1)) = o := by simpa [hs] using p3
  have d3' : ∀ a b x, x < 2 ^ (j + 1) → dep (T + lenR (j + 1) + 1 + lenI j + lenR (j + 1))
      (bφ o j b (a ^^ b) x) = 2 ^ (j + 2) + dR (j + 1) a b x := d3
  have r3' : ∀ n, n ≤ lenR (j + 1) → ∃ a b x, x < 2 ^ (j + 1) ∧
      pos (T + lenR (j + 1) + 1 + lenI j + n) = bφ o j b (a ^^ b) x := r3
  have S3' : ∀ n, n ≤ lenR (j + 1) → pos (T + lenR (j + 1) + 1 + lenI j + n) = o →
      ∀ a b x, x < 2 ^ (j + 1) → dep (T + lenR (j + 1) + 1 + lenI j + n) (bφ o j b (a ^^ b) x) ≤
        dep (T + lenR (j + 1) + 1 + lenI j + n) o := by
    intro n hn hpn a b x hx
    have := S3 n hn (by simpa [hs] using hpn) a b x hx
    simpa [hs] using this
  have hlen : lenC (j + 2) = lenR (j + 1) + 1 + lenI j + lenR (j + 1) := rfl
  have ht : T + lenC (j + 2) = T + lenR (j + 1) + 1 + lenI j + lenR (j + 1) := by rw [hlen]; ring
  refine ⟨by rw [ht]; exact p3', ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨a, b, x, hx, he⟩ := bφ_surj o j w hw
    have hw' : w = hb b (j + 2) ^^^ (hb a (j + 1) ^^^ x) := xor_right_inj' he
    rw [ht, he]
    have := d3' (b ^^ a) a x hx
    rw [xor_bool_cancel] at this
    rw [this, dR_block j (b ^^ a) a x hx, xor_bool_cancel, hw']
  · intro m hm
    rw [hlen] at hm
    by_cases c1 : m ≤ lenR (j + 1)
    · obtain ⟨a, b, x, hx, he⟩ := r1 m c1
      rw [he]; exact bφ_xor_lt o j a b hx
    by_cases c2 : m < lenR (j + 1) + 1 + lenI j
    · obtain ⟨a, b, x, hx, he⟩ := r2' (m - (lenR (j + 1) + 1)) (by omega)
      rw [show T + m = T + lenR (j + 1) + 1 + (m - (lenR (j + 1) + 1)) by omega, he]
      exact bφ_xor_lt o j _ _ (hb_xor_lt b hx)
    · obtain ⟨a, b, x, hx, he⟩ := r3' (m - (lenR (j + 1) + 1 + lenI j)) (by omega)
      rw [show T + m = T + lenR (j + 1) + 1 + lenI j + (m - (lenR (j + 1) + 1 + lenI j)) by omega,
        he]
      exact bφ_xor_lt o j _ _ hx
  · intro m hm hpm w hw
    rw [hlen] at hm
    obtain ⟨a, b, x, hx, he⟩ := bφ_surj o j w hw
    rw [he]
    by_cases c1 : m ≤ lenR (j + 1)
    · exact S1 m c1 hpm a b x hx
    by_cases c2 : m < lenR (j + 1) + 1 + lenI j
    · exfalso
      obtain ⟨a', b', x', hx', he'⟩ := r2' (m - (lenR (j + 1) + 1)) (by omega)
      rw [show T + m = T + lenR (j + 1) + 1 + (m - (lenR (j + 1) + 1)) by omega, he'] at hpm
      exact hne_o _ _ _ (hb_xor_lt _ hx') (by simp) hpm.symm
    · obtain ⟨n, rfl⟩ : ∃ n, m = lenR (j + 1) + 1 + lenI j + n :=
        ⟨m - (lenR (j + 1) + 1 + lenI j), by omega⟩
      rw [show T + (lenR (j + 1) + 1 + lenI j + n) = T + lenR (j + 1) + 1 + lenI j + n by ring]
        at hpm ⊢
      have := S3' n (by omega) hpm (b ^^ a) a x hx
      rwa [xor_bool_cancel] at this

theorem phaseC (k : ℕ) : PhaseC k := by
  match k with
  | 0 => exact phaseC_zero
  | 1 => exact phaseC_one
  | j + 2 => exact phaseC_succ2 j

/-- The block theorem. -/
theorem Q_spec (k : ℕ) : QSpec k := by
  induction k with
  | zero => exact Q_zero
  | succ k ih => exact Q_succ_of k ih (phaseC k)

end OeisA340488
