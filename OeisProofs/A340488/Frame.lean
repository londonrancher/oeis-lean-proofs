import OeisProofs.A340488.Bits

/-!
# OEIS A340488: frames

A *frame* of type `τ` with base `L` is an injective parametrisation `φ a b x` (`a b : Bool`,
`x < 2 ^ τ`) of `4 · 2 ^ τ` vertices such that a label `L + d` with `d < 2 ^ τ` toggles `a` and
xors `d` into `x`, and a label `L + 2 ^ τ + d` toggles `b` and xors `d` into `x`.  In the
walk these are exactly the vertices visited by an excursion of type `τ` with base `L`
(concretely `φ a b x = s ^^^ (a • L) ^^^ (b • (L + 2 ^ τ)) ^^^ x` when `2 ^ τ ∣ L`).

The sub-frames used in the recursive decomposition are obtained from a frame of type `τ + 1`
by explicit coordinate changes.
-/

namespace OeisA340488

structure Frame (φ : Bool → Bool → ℕ → ℕ) (L τ : ℕ) : Prop where
  move1 : ∀ a b x d, x < 2 ^ τ → d < 2 ^ τ → φ a b x ^^^ (L + d) = φ (!a) b (x ^^^ d)
  move2 : ∀ a b x d, x < 2 ^ τ → d < 2 ^ τ → φ a b x ^^^ (L + 2 ^ τ + d) = φ a (!b) (x ^^^ d)
  inj : ∀ a b x a' b' x', x < 2 ^ τ → x' < 2 ^ τ → φ a b x = φ a' b' x' →
    a = a' ∧ b = b' ∧ x = x'

theorem xor4 (p x q d : ℕ) : (p ^^^ x) ^^^ (q ^^^ d) = (p ^^^ q) ^^^ (x ^^^ d) := by
  rw [Nat.xor_assoc, Nat.xor_assoc, xor_left_comm' x q d]

theorem hb_xor_xor_two_pow (b : Bool) (τ x d : ℕ) :
    (hb b τ ^^^ x) ^^^ (2 ^ τ ^^^ d) = hb (!b) τ ^^^ (x ^^^ d) := by
  rw [xor4, hb_xor_two_pow]

theorem label_split {L τ d : ℕ} (hd : d < 2 ^ τ) : L + 2 ^ τ + d = L + (2 ^ τ ^^^ d) := by
  rw [Nat.add_assoc, two_pow_add_eq_xor hd]

theorem lt_succ_of_lt {τ d : ℕ} (hd : d < 2 ^ τ) : d < 2 ^ (τ + 1) := by
  rw [pow_succ]; omega

theorem two_pow_xor_lt {τ d : ℕ} (hd : d < 2 ^ τ) : 2 ^ τ ^^^ d < 2 ^ (τ + 1) := by
  have := hb_xor_lt true hd
  simpa using this

variable {φ : Bool → Bool → ℕ → ℕ} {L τ : ℕ}

/-- Sub-frames of the two halves of an excursion of type `τ + 1`. -/
theorem frame_half (hφ : Frame φ L (τ + 1)) (β : Bool) :
    Frame (fun a b x => φ (a ^^ b) β (hb b τ ^^^ x)) L τ where
  move1 a b x d hx hd := by
    rw [hφ.move1 _ _ _ _ (hb_xor_lt b hx) (lt_succ_of_lt hd), Nat.xor_assoc]
    cases a <;> cases b <;> rfl
  move2 a b x d hx hd := by
    rw [label_split hd, hφ.move1 _ _ _ _ (hb_xor_lt b hx) (two_pow_xor_lt hd),
      hb_xor_xor_two_pow]
    cases a <;> cases b <;> rfl
  inj a b x a' b' x' hx hx' h := by
    obtain ⟨h1, -, h3⟩ := hφ.inj _ _ _ _ _ _ (hb_xor_lt b hx) (hb_xor_lt b' hx') h
    obtain ⟨rfl, rfl⟩ := hb_xor_inj hx hx' h3
    refine ⟨?_, rfl, rfl⟩
    cases a <;> cases a' <;> cases b <;> simp_all

/-- First inner series of a series of type `τ + 1`. -/
theorem frame_r1 (hφ : Frame φ L (τ + 1)) :
    Frame (fun a b x => φ a b (hb a τ ^^^ x)) (L + 2 ^ τ) τ where
  move1 a b x d hx hd := by
    rw [label_split hd, hφ.move1 _ _ _ _ (hb_xor_lt a hx) (two_pow_xor_lt hd),
      hb_xor_xor_two_pow]
  move2 a b x d hx hd := by
    rw [show L + 2 ^ τ + 2 ^ τ + d = L + 2 ^ (τ + 1) + d by rw [pow_succ]; ring,
      hφ.move2 _ _ _ _ (hb_xor_lt a hx) (lt_succ_of_lt hd), Nat.xor_assoc]
  inj a b x a' b' x' hx hx' h := by
    obtain ⟨rfl, rfl, h3⟩ := hφ.inj _ _ _ _ _ _ (hb_xor_lt a hx) (hb_xor_lt a' hx') h
    exact ⟨rfl, rfl, (hb_xor_inj hx hx' h3).2⟩

/-- The middle excursion of a series of type `τ + 1`. -/
theorem frame_r2 (hφ : Frame φ L (τ + 1)) :
    Frame (fun a b x => φ a (!b) (hb (!a) τ ^^^ x)) (L + 2 ^ τ) τ where
  move1 a b x d hx hd := by
    rw [label_split hd, hφ.move1 _ _ _ _ (hb_xor_lt _ hx) (two_pow_xor_lt hd),
      hb_xor_xor_two_pow]
  move2 a b x d hx hd := by
    rw [show L + 2 ^ τ + 2 ^ τ + d = L + 2 ^ (τ + 1) + d by rw [pow_succ]; ring,
      hφ.move2 _ _ _ _ (hb_xor_lt _ hx) (lt_succ_of_lt hd), Nat.xor_assoc]
  inj a b x a' b' x' hx hx' h := by
    obtain ⟨rfl, h2, h3⟩ := hφ.inj _ _ _ _ _ _ (hb_xor_lt _ hx) (hb_xor_lt _ hx') h
    refine ⟨rfl, ?_, (hb_xor_inj hx hx' h3).2⟩
    cases b <;> cases b' <;> simp_all

/-- Second inner series of a series of type `τ + 1`. -/
theorem frame_r3 (hφ : Frame φ L (τ + 1)) :
    Frame (fun a b x => φ false (a ^^ b) (hb b τ ^^^ x)) (L + 2 ^ (τ + 1)) τ where
  move1 a b x d hx hd := by
    rw [hφ.move2 _ _ _ _ (hb_xor_lt b hx) (lt_succ_of_lt hd), Nat.xor_assoc]
    cases a <;> cases b <;> rfl
  move2 a b x d hx hd := by
    rw [label_split hd, hφ.move2 _ _ _ _ (hb_xor_lt b hx) (two_pow_xor_lt hd),
      hb_xor_xor_two_pow]
    cases a <;> cases b <;> rfl
  inj a b x a' b' x' hx hx' h := by
    obtain ⟨-, h2, h3⟩ := hφ.inj _ _ _ _ _ _ (hb_xor_lt b hx) (hb_xor_lt b' hx') h
    obtain ⟨rfl, rfl⟩ := hb_xor_inj hx hx' h3
    refine ⟨?_, rfl, rfl⟩
    cases a <;> cases a' <;> cases b <;> simp_all

/-- The middle excursion of the third phase of a block. -/
theorem frame_mid (hφ : Frame φ L (τ + 1)) :
    Frame (fun a b x => φ true (!(a ^^ b)) (hb b τ ^^^ x)) (L + 2 ^ (τ + 1)) τ where
  move1 a b x d hx hd := by
    rw [hφ.move2 _ _ _ _ (hb_xor_lt b hx) (lt_succ_of_lt hd), Nat.xor_assoc]
    cases a <;> cases b <;> rfl
  move2 a b x d hx hd := by
    rw [label_split hd, hφ.move2 _ _ _ _ (hb_xor_lt b hx) (two_pow_xor_lt hd),
      hb_xor_xor_two_pow]
    cases a <;> cases b <;> rfl
  inj a b x a' b' x' hx hx' h := by
    obtain ⟨-, h2, h3⟩ := hφ.inj _ _ _ _ _ _ (hb_xor_lt b hx) (hb_xor_lt b' hx') h
    obtain ⟨rfl, rfl⟩ := hb_xor_inj hx hx' h3
    refine ⟨?_, rfl, rfl⟩
    cases a <;> cases a' <;> cases b <;> simp_all

theorem Frame.ne (hφ : Frame φ L τ) {a b x a' b' x'} (hx : x < 2 ^ τ) (hx' : x' < 2 ^ τ)
    (h : ¬ (a = a' ∧ b = b' ∧ x = x')) : φ a b x ≠ φ a' b' x' :=
  fun e => h (hφ.inj _ _ _ _ _ _ hx hx' e)

end OeisA340488
