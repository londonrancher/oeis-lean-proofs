import OeisProofs.A340488.Defs
import OeisProofs.A340488.Cp
import OeisProofs.A340488.Frame

/-!
# OEIS A340488: excursions and series of excursions

`ISpec τ`: an *excursion of type `τ`* with base `L` in a frame `φ`.  If the walk stands at
`φ false false 0` and every vertex of the frame has `L` departures, then after `lenI τ` steps
the walk reaches `φ false false 0 ^^^ (L + 2 ^ (τ + 1))` and the departure counts of the frame
have become `L + dI τ`.

`RSpec τ`: a *series* of `2 ^ τ - 1` inner excursions from `φ false false 0`.  If the counts
are `L + rho τ`, then after `lenR τ` steps the walk is back at `φ false false 0` with counts
`L + dR τ`; moreover, whenever it is at `φ false false 0` during the series, no vertex of the
frame has more departures than `φ false false 0`.

Both are proved by a simultaneous induction on `τ`:
an excursion of type `τ + 1` = two excursions of type `τ` + a series of type `τ + 1` + one step;
a series of type `τ + 1` = a series of type `τ` + one step + an excursion of type `τ` + a
series of type `τ`.
-/

namespace OeisA340488

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

/-- `(lenI τ, lenR τ)`. -/
def lens : ℕ → ℕ × ℕ
  | 0 => (7, 0)
  | τ + 1 =>
    ((lens τ).1 + (lens τ).1 + ((lens τ).2 + 1 + (lens τ).1 + (lens τ).2) + 1,
      (lens τ).2 + 1 + (lens τ).1 + (lens τ).2)

/-- Length of an excursion of type `τ`. -/
def lenI (τ : ℕ) : ℕ := (lens τ).1

/-- Length of a series of type `τ`. -/
def lenR (τ : ℕ) : ℕ := (lens τ).2

theorem lenI_zero : lenI 0 = 7 := rfl

theorem lenR_zero : lenR 0 = 0 := rfl

theorem lenR_succ (τ : ℕ) : lenR (τ + 1) = lenR τ + 1 + lenI τ + lenR τ := rfl

theorem lenI_succ (τ : ℕ) : lenI (τ + 1) = lenI τ + lenI τ + lenR (τ + 1) + 1 := rfl

def ISpec (τ : ℕ) : Prop :=
  ∀ (φ : Bool → Bool → ℕ → ℕ) (L o t : ℕ), Frame φ L τ →
    φ false false 0 ^^^ (L + 2 ^ (τ + 1)) = o → pos t = φ false false 0 →
    (∀ a b x, x < 2 ^ τ → dep t (φ a b x) = L) →
    pos (t + lenI τ) = o ∧
    (∀ a b x, x < 2 ^ τ → dep (t + lenI τ) (φ a b x) = L + dI τ a b x) ∧
    (∀ n, n < lenI τ → ∃ a b x, x < 2 ^ τ ∧ pos (t + n) = φ a b x)

def RSpec (τ : ℕ) : Prop :=
  ∀ (φ : Bool → Bool → ℕ → ℕ) (L t : ℕ), Frame φ L τ → pos t = φ false false 0 →
    (∀ a b x, x < 2 ^ τ → dep t (φ a b x) = L + rho τ a b x) →
    pos (t + lenR τ) = φ false false 0 ∧
    (∀ a b x, x < 2 ^ τ → dep (t + lenR τ) (φ a b x) = L + dR τ a b x) ∧
    (∀ n, n ≤ lenR τ → ∃ a b x, x < 2 ^ τ ∧ pos (t + n) = φ a b x) ∧
    (∀ n, n ≤ lenR τ → pos (t + n) = φ false false 0 →
      ∀ a b x, x < 2 ^ τ → dep (t + n) (φ a b x) ≤ dep (t + n) (φ false false 0))

/-! ## Helpers -/

variable {φ : Bool → Bool → ℕ → ℕ} {L τ : ℕ}

theorem Frame.step_dep (hφ : Frame φ L τ) {t x0 x : ℕ} {a0 b0 a b : Bool}
    (hx0 : x0 < 2 ^ τ) (hx : x < 2 ^ τ) (hp : pos t = φ a0 b0 x0) :
    dep (t + 1) (φ a b x) = dep t (φ a b x) + if a0 = a ∧ b0 = b ∧ x0 = x then 1 else 0 := by
  rw [dep_succ, hp]
  congr 1
  by_cases h : a0 = a ∧ b0 = b ∧ x0 = x
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  · simp [h, hφ.ne hx0 hx h]

theorem frozen {ψ : Bool → Bool → ℕ → ℕ} {t n v : ℕ}
    (hpos : ∀ i, i < n → ∃ a b x, x < 2 ^ τ ∧ pos (t + i) = ψ a b x)
    (hv : ∀ a b x, x < 2 ^ τ → ψ a b x ≠ v) : dep (t + n) v = dep t v := by
  apply dep_frame
  intro i hi h
  obtain ⟨a, b, x, hx, he⟩ := hpos i hi
  exact hv a b x hx (he.symm.trans h)

theorem hb_xor_ne {b c : Bool} {x y : ℕ} (hx : x < 2 ^ τ) (hy : y < 2 ^ τ) (h : b ≠ c) :
    hb b τ ^^^ x ≠ hb c τ ^^^ y := fun e => h (hb_xor_inj hx hy e).1

theorem two_pow_pos' (τ : ℕ) : 0 < 2 ^ τ := by positivity

theorem lt_two_pow_succ {x : ℕ} (hx : x < 2 ^ τ) : x < 2 ^ (τ + 1) := by
  rw [pow_succ]; omega

theorem xor_bool_cancel (b h : Bool) : ((b ^^ h) ^^ h) = b := by cases b <;> cases h <;> rfl

/-! ## Base cases -/

theorem I_zero : ISpec 0 := by
  intro φ L o t hφ hexit hp hd
  have m1 : ∀ a b, φ a b 0 ^^^ L = φ (!a) b 0 := fun a b => by
    simpa using hφ.move1 a b 0 0 (by norm_num) (by norm_num)
  have m2 : ∀ a b, φ a b 0 ^^^ (L + 1) = φ a (!b) 0 := fun a b => by
    simpa using hφ.move2 a b 0 0 (by norm_num) (by norm_num)
  have hex : φ false false 0 ^^^ (L + 2) = o := by simpa using hexit
  have h1 : (0 : ℕ) < 2 ^ 0 := by norm_num
  have st : ∀ {t' : ℕ} {a0 b0 : Bool} (a b : Bool), pos t' = φ a0 b0 0 →
      dep (t' + 1) (φ a b 0) = dep t' (φ a b 0) + if a0 = a ∧ b0 = b then 1 else 0 := by
    intro t' a0 b0 a b hp'
    rw [hφ.step_dep h1 h1 hp']
    simp
  have d0 : ∀ a b, dep t (φ a b 0) = L := fun a b => hd a b 0 h1
  -- step 1
  have p1 : pos (t + 1) = φ true false 0 := by rw [pos_succ, hp, d0]; simpa using m1 false false
  have d1 : ∀ a b, dep (t + 1) (φ a b 0) = L + if a = false ∧ b = false then 1 else 0 := by
    intro a b; rw [st a b hp, d0]; cases a <;> cases b <;> simp
  -- step 2
  have p2 : pos (t + 2) = φ false false 0 := by
    rw [show t + 2 = t + 1 + 1 by ring, pos_succ, p1, d1]; simpa using m1 true false
  have d2 : ∀ a b, dep (t + 2) (φ a b 0) = L + if b = false then 1 else 0 := by
    intro a b; rw [show t + 2 = t + 1 + 1 by ring, st a b p1, d1]; cases a <;> cases b <;> simp
  -- step 3
  have p3 : pos (t + 3) = φ false true 0 := by
    rw [show t + 3 = t + 2 + 1 by ring, pos_succ, p2, d2]; simpa using m2 false false
  have d3 : ∀ a b, dep (t + 3) (φ a b 0) = L + (if b = false then 1 else 0) +
      if a = false ∧ b = false then 1 else 0 := by
    intro a b; rw [show t + 3 = t + 2 + 1 by ring, st a b p2, d2]; cases a <;> cases b <;> simp
  -- step 4
  have p4 : pos (t + 4) = φ true true 0 := by
    rw [show t + 4 = t + 3 + 1 by ring, pos_succ, p3, d3]; simpa using m1 false true
  have d4 : ∀ a b, dep (t + 4) (φ a b 0) = L + (if b = false then 1 else 0) +
      (if a = false then 1 else 0) := by
    intro a b; rw [show t + 4 = t + 3 + 1 by ring, st a b p3, d3]; cases a <;> cases b <;> simp
  -- step 5
  have p5 : pos (t + 5) = φ false true 0 := by
    rw [show t + 5 = t + 4 + 1 by ring, pos_succ, p4, d4]; simpa using m1 true true
  have d5 : ∀ a b, dep (t + 5) (φ a b 0) = L + 1 + (if a = false ∧ b = false then 1 else 0) := by
    intro a b; rw [show t + 5 = t + 4 + 1 by ring, st a b p4, d4]; cases a <;> cases b <;> simp
  -- step 6
  have p6 : pos (t + 6) = φ false false 0 := by
    rw [show t + 6 = t + 5 + 1 by ring, pos_succ, p5, d5]; simpa using m2 false true
  have d6 : ∀ a b, dep (t + 6) (φ a b 0) = L + 1 + (if a = false then 1 else 0) := by
    intro a b; rw [show t + 6 = t + 5 + 1 by ring, st a b p5, d5]; cases a <;> cases b <;> simp
  -- step 7
  refine ⟨?_, ?_, ?_⟩
  · rw [lenI_zero, show t + 7 = t + 6 + 1 by ring, pos_succ, p6, d6]
    simpa [show L + 1 + 1 = L + 2 by ring] using hex
  · intro a b x hx
    obtain rfl : x = 0 := by simpa using hx
    rw [lenI_zero, show t + 7 = t + 6 + 1 by ring, st a b p6, d6]
    cases a <;> cases b <;> simp [dI, Cp]
  · intro n hn
    rw [lenI_zero] at hn
    interval_cases n
    · exact ⟨false, false, 0, h1, by simpa using hp⟩
    · exact ⟨true, false, 0, h1, p1⟩
    · exact ⟨false, false, 0, h1, p2⟩
    · exact ⟨false, true, 0, h1, p3⟩
    · exact ⟨true, true, 0, h1, p4⟩
    · exact ⟨false, true, 0, h1, p5⟩
    · exact ⟨false, false, 0, h1, p6⟩

theorem R_zero : RSpec 0 := by
  intro φ L t hφ hp hd
  refine ⟨by simpa [lenR_zero] using hp, ?_, ?_, ?_⟩
  · intro a b x hx
    rw [lenR_zero, Nat.add_zero, hd a b x hx, rho_zero_eq_dR a b x hx]
  · intro n hn
    obtain rfl : n = 0 := by simpa [lenR_zero] using hn
    exact ⟨false, false, 0, by norm_num, by simpa using hp⟩
  · intro n hn _ a b x hx
    obtain rfl : n = 0 := by simpa [lenR_zero] using hn
    rw [Nat.add_zero, hd a b x hx, hd false false 0 (by norm_num)]
    have := rho_le 0 a b x hx
    omega


theorem zero_ne_hb_true {x : ℕ} (hx : x < 2 ^ τ) : (0 : ℕ) ≠ hb true τ ^^^ x := by
  rw [hb_xor_eq_add true hx]; simp; positivity

/-! ## Series of type `τ + 1` -/

theorem R_succ (τ : ℕ) (hR : RSpec τ) (hI : ISpec τ) : RSpec (τ + 1) := by
  intro φ L t hφ hp hd
  have hP := two_pow_pos' τ
  have hP1 := two_pow_pos' (τ + 1)
  have e1 : (2 : ℕ) ^ (τ + 1) = 2 ^ τ + 2 ^ τ := two_pow_succ' τ
  -- vertices of the form `φ a c (hb a τ ^^^ y)` are exactly those of the first series
  have notin1 : ∀ (a c : Bool) (y : ℕ), y < 2 ^ τ → ∀ (a' b' : Bool) (x' : ℕ), x' < 2 ^ τ →
      φ a' b' (hb a' τ ^^^ x') ≠ φ a c (hb (!a) τ ^^^ y) := by
    intro a c y hy a' b' x' hx'
    apply hφ.ne (hb_xor_lt _ hx') (hb_xor_lt _ hy)
    rintro ⟨rfl, -, h⟩
    exact hb_xor_ne hx' hy (by cases a' <;> simp) h
  have notin2 : ∀ (a c : Bool) (y : ℕ), y < 2 ^ τ → ∀ (a' b' : Bool) (x' : ℕ), x' < 2 ^ τ →
      φ a' (!b') (hb (!a') τ ^^^ x') ≠ φ a c (hb a τ ^^^ y) := by
    intro a c y hy a' b' x' hx'
    apply hφ.ne (hb_xor_lt _ hx') (hb_xor_lt _ hy)
    rintro ⟨rfl, -, h⟩
    exact hb_xor_ne hx' hy (by cases a' <;> simp) h
  have notin3 : ∀ (c : Bool) (z : ℕ), z < 2 ^ (τ + 1) → ∀ (a' b' : Bool) (x' : ℕ), x' < 2 ^ τ →
      φ false (a' ^^ b') (hb b' τ ^^^ x') ≠ φ true c z := by
    intro c z hz a' b' x' hx'
    apply hφ.ne (hb_xor_lt _ hx') hz
    rintro ⟨h, -, -⟩
    exact Bool.false_ne_true h
  -- Step 1: the first series of type `τ`
  obtain ⟨p1, d1, r1, S1⟩ := hR (fun a b x => φ a b (hb a τ ^^^ x)) (L + 2 ^ τ) t (frame_r1 hφ)
    (by simpa using hp)
    (by
      intro a b x hx
      show dep t (φ a b (hb a τ ^^^ x)) = _
      rw [hd a b _ (hb_xor_lt a hx), rho_hb τ a b x hx]; ring)
  have p1' : pos (t + lenR τ) = φ false false 0 := by simpa using p1
  have d1' : ∀ a b x, x < 2 ^ τ →
      dep (t + lenR τ) (φ a b (hb a τ ^^^ x)) = L + 2 ^ τ + dR τ a b x := d1
  have r1' : ∀ n, n < lenR τ →
      ∃ a b x, x < 2 ^ τ ∧ pos (t + n) = φ a b (hb a τ ^^^ x) :=
    fun n hn => r1 n (by omega)
  -- Step 2: the step from the origin into the middle excursion
  have ds1 : dep (t + lenR τ) (φ false false 0) = L + 2 ^ (τ + 1) + 2 ^ τ := by
    have := d1' false false 0 hP
    simp [dR, Cp_zero] at this
    rw [this]; ring
  have p1s : pos (t + lenR τ + 1) = φ false true (2 ^ τ) := by
    rw [pos_succ, p1', ds1]
    simpa using hφ.move2 false false 0 (2 ^ τ) (by positivity) (by omega)
  have dstep : ∀ v, dep (t + lenR τ + 1) v =
      dep (t + lenR τ) v + if φ false false 0 = v then 1 else 0 := fun v => by
    rw [dep_succ, p1']
  -- Step 3: the middle excursion of type `τ`
  have hexit2 : φ false (!false) (hb (!false) τ ^^^ 0) ^^^ (L + 2 ^ τ + 2 ^ (τ + 1)) =
      φ false false 0 := by
    have := hφ.move2 false true (2 ^ τ) (2 ^ τ) (by omega) (by omega)
    simp only [Bool.not_false, hb_true, Nat.xor_zero, Bool.not_true, Nat.xor_self] at this ⊢
    rw [show L + 2 ^ τ + 2 ^ (τ + 1) = L + 2 ^ (τ + 1) + 2 ^ τ by ring, this]
  have pre2 : ∀ a b x, x < 2 ^ τ →
      dep (t + lenR τ + 1) (φ a (!b) (hb (!a) τ ^^^ x)) = L + 2 ^ τ := by
    intro a b x hx
    rw [dstep, frozen r1' (notin1 a (!b) x hx), hd _ _ _ (hb_xor_lt _ hx),
      rho_hb_not τ a (!b) x hx]
    have : φ false false 0 ≠ φ a (!b) (hb (!a) τ ^^^ x) := by
      apply hφ.ne hP1 (hb_xor_lt _ hx)
      rintro ⟨rfl, -, h⟩
      exact zero_ne_hb_true hx (by simpa using h)
    simp [this]
  obtain ⟨p2, d2, r2⟩ := hI (fun a b x => φ a (!b) (hb (!a) τ ^^^ x)) (L + 2 ^ τ)
    (φ false false 0) (t + lenR τ + 1) (frame_r2 hφ) hexit2 (by simpa using p1s) pre2
  have d2' : ∀ a b x, x < 2 ^ τ → dep (t + lenR τ + 1 + lenI τ) (φ a (!b) (hb (!a) τ ^^^ x)) =
      L + 2 ^ τ + dI τ a b x := d2
  have r2' : ∀ n, n < lenI τ → ∃ a b x, x < 2 ^ τ ∧
      pos (t + lenR τ + 1 + n) = φ a (!b) (hb (!a) τ ^^^ x) := r2
  -- counts of the vertices `φ true _ _` after the middle excursion
  have dT2 : ∀ (b h : Bool) (y : ℕ), y < 2 ^ τ →
      dep (t + lenR τ + 1 + lenI τ) (φ true b (hb h τ ^^^ y)) = L + 2 ^ (τ + 1) := by
    intro b h y hy
    cases h
    · have := d2' true (!b) y hy
      simp only [Bool.not_not, Bool.not_true] at this
      rw [this]; simp [dI]; omega
    · have : φ false false 0 ≠ φ true b (hb true τ ^^^ y) :=
        hφ.ne hP1 (hb_xor_lt _ hy) (by simp)
      rw [frozen r2' (notin2 true b y hy), dstep, d1' true b y hy, ite_eq_right_iff.mpr (fun h' => absurd h' this)]
      simp [dR]; omega
  -- Step 4: the second series of type `τ`
  have pre4 : ∀ a b x, x < 2 ^ τ →
      dep (t + lenR τ + 1 + lenI τ) (φ false (a ^^ b) (hb b τ ^^^ x)) =
        L + 2 ^ (τ + 1) + rho τ a b x := by
    intro a b x hx
    cases b
    · simp only [Bool.xor_false]
      rw [frozen r2' (notin2 false a x hx), dstep, d1' false a x hx]
      have hind : (if φ false false 0 = φ false a (hb false τ ^^^ x) then 1 else 0) =
          (if a = false ∧ x = 0 then 1 else 0) := by
        by_cases h : a = false ∧ x = 0
        · obtain ⟨rfl, rfl⟩ := h; simp
        · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), ite_eq_right_iff.mpr]
          intro e
          have := hφ.inj _ _ _ _ _ _ hP1 (hb_xor_lt false hx) e
          simp at this
          exact (h ⟨this.1, by omega⟩).elim
      rw [hind]
      have := dR_rho τ a false x hx
      omega
    · have := d2' false a x hx
      simp only [Bool.not_false] at this
      simp only [Bool.xor_true]
      rw [this]
      have := dI_rho τ a true x hx
      omega
  obtain ⟨p3, d3, r3, S3⟩ := hR (fun a b x => φ false (a ^^ b) (hb b τ ^^^ x)) (L + 2 ^ (τ + 1))
    (t + lenR τ + 1 + lenI τ) (frame_r3 hφ) (by simpa using p2) pre4
  have d3' : ∀ a b x, x < 2 ^ τ → dep (t + lenR τ + 1 + lenI τ + lenR τ)
      (φ false (a ^^ b) (hb b τ ^^^ x)) = L + 2 ^ (τ + 1) + dR τ a b x := d3
  have r3' : ∀ n, n ≤ lenR τ → ∃ a b x, x < 2 ^ τ ∧
      pos (t + lenR τ + 1 + lenI τ + n) = φ false (a ^^ b) (hb b τ ^^^ x) := r3
  have ht : t + lenR (τ + 1) = t + lenR τ + 1 + lenI τ + lenR τ := by rw [lenR_succ]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht]; simpa using p3
  · intro a b x hx
    rw [ht]
    obtain ⟨h, y, hy, rfl⟩ := exists_hb_xor hx
    cases a
    · have := d3' (b ^^ h) h y hy
      rw [xor_bool_cancel] at this
      rw [this, Nat.add_assoc, dR_succ τ b h y hy]
    · rw [frozen (fun i hi => r3' i (by omega)) (notin3 b _ hx), dT2 b h y hy]
      simp [dR]
  · intro n hn
    rw [lenR_succ] at hn
    by_cases c1 : n ≤ lenR τ
    · obtain ⟨a, b, x, hx, he⟩ := r1 n c1
      exact ⟨a, b, _, hb_xor_lt a hx, he⟩
    by_cases c2 : n < lenR τ + 1 + lenI τ
    · obtain ⟨a, b, x, hx, he⟩ := r2' (n - (lenR τ + 1)) (by omega)
      refine ⟨a, !b, _, hb_xor_lt (!a) hx, ?_⟩
      rw [← he]; congr 1; omega
    · obtain ⟨a, b, x, hx, he⟩ := r3' (n - (lenR τ + 1 + lenI τ)) (by omega)
      refine ⟨false, a ^^ b, _, hb_xor_lt b hx, ?_⟩
      rw [← he]; congr 1; omega
  · intro n hn hpn a b x hx
    rw [lenR_succ] at hn
    obtain ⟨h, y, hy, rfl⟩ := exists_hb_xor hx
    by_cases c1 : n ≤ lenR τ
    · by_cases hah : h = a
      · subst hah
        have := S1 n c1 (by simpa using hpn) h b y hy
        simpa using this
      · have hv : dep (t + n) (φ a b (hb h τ ^^^ y)) = dep t (φ a b (hb h τ ^^^ y)) := by
          refine frozen (fun i hi => r1 i (by omega)) ?_
          intro a' b' x' hx'
          apply hφ.ne (hb_xor_lt _ hx') (hb_xor_lt _ hy)
          rintro ⟨rfl, -, e⟩
          exact hah (hb_xor_inj hx' hy e).1.symm
        rw [hv, hd _ _ _ (hb_xor_lt h hy)]
        have h2 := dep_mono t n (φ false false 0)
        rw [hd false false 0 (by positivity)] at h2
        have h3 := rho_le (τ + 1) a b (hb h τ ^^^ y) (hb_xor_lt h hy)
        omega
    by_cases c2 : n < lenR τ + 1 + lenI τ
    · exfalso
      obtain ⟨a', b', x', hx', he⟩ := r2' (n - (lenR τ + 1)) (by omega)
      rw [show t + n = t + lenR τ + 1 + (n - (lenR τ + 1)) by omega, he] at hpn
      apply hφ.ne (hb_xor_lt _ hx') hP1 _ hpn
      rintro ⟨rfl, -, e⟩
      exact zero_ne_hb_true hx' (by simpa using e.symm)
    · obtain ⟨m, rfl⟩ : ∃ m, n = lenR τ + 1 + lenI τ + m := ⟨n - (lenR τ + 1 + lenI τ), by omega⟩
      have hm : m ≤ lenR τ := by omega
      rw [show t + (lenR τ + 1 + lenI τ + m) = t + lenR τ + 1 + lenI τ + m by ring] at hpn ⊢
      cases a
      · have := S3 m hm (by simpa using hpn) (b ^^ h) h y hy
        simp only [xor_bool_cancel] at this
        simpa using this
      · rw [frozen (fun i hi => r3' i (by omega)) (notin3 b _ (hb_xor_lt h hy)), dT2 b h y hy]
        have h2 := dep_mono (t + lenR τ + 1 + lenI τ) m (φ false false 0)
        have h4 := pre4 false false 0 hP
        simp only [Bool.xor_false, hb_false, Nat.xor_zero] at h4
        omega


/-! ## Excursions of type `τ + 1` -/

theorem I_succ (τ : ℕ) (hI : ISpec τ) (hR : RSpec (τ + 1)) : ISpec (τ + 1) := by
  intro φ L o t hφ hexit hp hd
  have hP := two_pow_pos' τ
  have hP1 := two_pow_pos' (τ + 1)
  have notinA : ∀ (c : Bool) (z : ℕ), z < 2 ^ (τ + 1) → ∀ (a' b' : Bool) (x' : ℕ), x' < 2 ^ τ →
      φ (a' ^^ b') false (hb b' τ ^^^ x') ≠ φ c true z := by
    intro c z hz a' b' x' hx'
    apply hφ.ne (hb_xor_lt _ hx') hz
    rintro ⟨-, h, -⟩
    exact Bool.false_ne_true h
  have notinB : ∀ (c : Bool) (z : ℕ), z < 2 ^ (τ + 1) → ∀ (a' b' : Bool) (x' : ℕ), x' < 2 ^ τ →
      φ (a' ^^ b') true (hb b' τ ^^^ x') ≠ φ c false z := by
    intro c z hz a' b' x' hx'
    apply hφ.ne (hb_xor_lt _ hx') hz
    rintro ⟨-, h, -⟩
    exact Bool.false_ne_true h.symm
  -- first half: an excursion of type `τ` on the vertices `φ _ false _`
  have exA : φ (false ^^ false) false (hb false τ ^^^ 0) ^^^ (L + 2 ^ (τ + 1)) =
      φ false true 0 := by
    have := hφ.move2 false false 0 0 hP1 hP1
    simpa using this
  obtain ⟨pA, dA, rA⟩ := hI (fun a b x => φ (a ^^ b) false (hb b τ ^^^ x)) L (φ false true 0) t
    (frame_half hφ false) exA (by simpa using hp) (fun a b x hx => hd _ _ _ (hb_xor_lt b hx))
  have rA' : ∀ n, n < lenI τ → ∃ a b x, x < 2 ^ τ ∧
      pos (t + n) = φ (a ^^ b) false (hb b τ ^^^ x) := rA
  have dA' : ∀ a b x, x < 2 ^ τ →
      dep (t + lenI τ) (φ (a ^^ b) false (hb b τ ^^^ x)) = L + dI τ a b x := dA
  -- second half: an excursion of type `τ` on the vertices `φ _ true _`
  have exB : φ (false ^^ false) true (hb false τ ^^^ 0) ^^^ (L + 2 ^ (τ + 1)) =
      φ false false 0 := by
    have := hφ.move2 false true 0 0 hP1 hP1
    simpa using this
  have preB : ∀ a b x, x < 2 ^ τ → dep (t + lenI τ) (φ (a ^^ b) true (hb b τ ^^^ x)) = L := by
    intro a b x hx
    rw [frozen rA' (notinA _ _ (hb_xor_lt b hx)), hd _ _ _ (hb_xor_lt b hx)]
  obtain ⟨pB, dB, rB⟩ := hI (fun a b x => φ (a ^^ b) true (hb b τ ^^^ x)) L (φ false false 0)
    (t + lenI τ) (frame_half hφ true) exB (by simpa using pA) preB
  have rB' : ∀ n, n < lenI τ → ∃ a b x, x < 2 ^ τ ∧
      pos (t + lenI τ + n) = φ (a ^^ b) true (hb b τ ^^^ x) := rB
  have dB' : ∀ a b x, x < 2 ^ τ →
      dep (t + lenI τ + lenI τ) (φ (a ^^ b) true (hb b τ ^^^ x)) = L + dI τ a b x := dB
  -- the series of type `τ + 1`
  have preR : ∀ a b x, x < 2 ^ (τ + 1) →
      dep (t + lenI τ + lenI τ) (φ a b x) = L + rho (τ + 1) a b x := by
    intro a b x hx
    obtain ⟨h, y, hy, rfl⟩ := exists_hb_xor hx
    rw [← dI_eq_rho τ a h b y hy]
    cases b
    · rw [frozen rB' (notinB a _ (hb_xor_lt h hy))]
      have := dA' (a ^^ h) h y hy
      rw [xor_bool_cancel] at this
      exact this
    · have := dB' (a ^^ h) h y hy
      rw [xor_bool_cancel] at this
      exact this
  obtain ⟨pR, dR', rR, -⟩ := hR φ L (t + lenI τ + lenI τ) hφ pB preR
  have ds : dep (t + lenI τ + lenI τ + lenR (τ + 1)) (φ false false 0) = L + 2 ^ (τ + 1 + 1) := by
    have := dR' false false 0 hP1
    simp [dR, Cp_zero] at this
    rw [this]
  have ht : t + lenI (τ + 1) = t + lenI τ + lenI τ + lenR (τ + 1) + 1 := by rw [lenI_succ]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [ht, pos_succ, pR, ds]; exact hexit
  · intro a b x hx
    rw [ht, dep_succ, pR, dR' a b x hx, dI_eq_dR]
    have hind : (if φ false false 0 = φ a b x then 1 else 0) =
        (if a = false ∧ b = false ∧ x = 0 then 1 else 0) := by
      by_cases h : a = false ∧ b = false ∧ x = 0
      · obtain ⟨rfl, rfl, rfl⟩ := h; simp
      · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
        have : φ false false 0 ≠ φ a b x := hφ.ne hP1 hx (by
          rintro ⟨rfl, rfl, rfl⟩; exact h ⟨rfl, rfl, rfl⟩)
        simp [this]
    rw [hind]; ring
  · intro n hn
    rw [lenI_succ] at hn
    by_cases c1 : n < lenI τ
    · obtain ⟨a, b, x, hx, he⟩ := rA' n c1
      exact ⟨a ^^ b, false, _, hb_xor_lt b hx, he⟩
    by_cases c2 : n < lenI τ + lenI τ
    · obtain ⟨a, b, x, hx, he⟩ := rB' (n - lenI τ) (by omega)
      refine ⟨a ^^ b, true, _, hb_xor_lt b hx, ?_⟩
      rw [← he]; congr 1; omega
    · obtain ⟨a, b, x, hx, he⟩ := rR (n - (lenI τ + lenI τ)) (by omega)
      refine ⟨a, b, x, hx, ?_⟩
      rw [← he]; congr 1; omega

theorem spec_all (τ : ℕ) : ISpec τ ∧ RSpec τ := by
  induction τ with
  | zero => exact ⟨I_zero, R_zero⟩
  | succ τ ih =>
    have hR := R_succ τ ih.2 ih.1
    exact ⟨I_succ τ ih.1 hR, hR⟩

theorem I_spec (τ : ℕ) : ISpec τ := (spec_all τ).1

theorem R_spec (τ : ℕ) : RSpec τ := (spec_all τ).2

end OeisA340488
