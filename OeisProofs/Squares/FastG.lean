import OeisProofs.Life.Basic
import OeisProofs.Life.Period
import OeisProofs.Life.Osc
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Intervals

/-!
# A bit-parallel executable model of Life (for kernel evaluation)

The box has `482` columns and `482` rows. Bit `j` of a natural number `M` is the cell
`dec j = (j % 482 - 212, j / 482 - 212)`. A valid board (`valid`) has no live cell in row `0`, in
rows `≥ 481`, or in the columns `0` and `481`.

`lifeN` computes the next generation of all cells at once: the eight neighbour boards are shifts
of `M` by `1, 481, 482, 483` bit positions, and a bit-sliced adder computes the neighbour count
modulo 8. The kernel evaluates the shifts and the bitwise operations with its GMP-accelerated
`Nat` primitives.

* `fstep_rep`/`go_rep`: a successful fast run represents the faithful run `Life.run`.
* `card_of_rep`: `pc 18 M` is the population.
* `rep_enc`: an explicit list of cells is represented by `enc`.
-/

namespace Squares.FastG

open Life

/-- The cell of bit `j`. -/
def dec (j : ℕ) : C := (((j % 482 : ℕ) : ℤ) - 212, ((j / 482 : ℕ) : ℤ) - 212)

/-- The bits of columns `0` and `481` in rows `< h`. -/
def colM : ℕ → ℕ
  | 0 => 0
  | h + 1 => colM h ||| (2 ^ (482 * h) ||| 2 ^ (482 * h + 481))

/-- Validity of a board. -/
def valid (M : ℕ) : Bool :=
  M % 2 ^ 482 == 0 && M >>> (482 * 481) == 0 && M &&& colM 482 == 0

/-- The bit-sliced neighbour count and the B3/S23 rule. -/
def adderN (n1 n2 n3 n4 n5 n6 n7 n8 a : ℕ) : ℕ :=
  let sa := n1 ^^^ n2 ^^^ n3
  let ca := (n1 &&& n2) ||| (n3 &&& (n1 ^^^ n2))
  let sb := n4 ^^^ n5 ^^^ n6
  let cb := (n4 &&& n5) ||| (n6 &&& (n4 ^^^ n5))
  let sc := n7 ^^^ n8
  let cc := n7 &&& n8
  let s0 := sa ^^^ sb ^^^ sc
  let cd := (sa &&& sb) ||| (sc &&& (sa ^^^ sb))
  let u := ca ^^^ cb ^^^ cc
  let w := (ca &&& cb) ||| (cc &&& (ca ^^^ cb))
  let s1 := u ^^^ cd
  let w2 := u &&& cd
  let s2 := w ^^^ w2
  let t := s1 &&& (s0 ||| a)
  t ^^^ (t &&& s2)

/-- The same formula on one bit. -/
def adderB (n1 n2 n3 n4 n5 n6 n7 n8 a : Bool) : Bool :=
  let sa := n1 ^^ n2 ^^ n3
  let ca := (n1 && n2) || (n3 && (n1 ^^ n2))
  let sb := n4 ^^ n5 ^^ n6
  let cb := (n4 && n5) || (n6 && (n4 ^^ n5))
  let sc := n7 ^^ n8
  let cc := n7 && n8
  let s0 := sa ^^ sb ^^ sc
  let cd := (sa && sb) || (sc && (sa ^^ sb))
  let u := ca ^^ cb ^^ cc
  let w := (ca && cb) || (cc && (ca ^^ cb))
  let s1 := u ^^ cd
  let w2 := u && cd
  let s2 := w ^^ w2
  let t := s1 && (s0 || a)
  t ^^ (t && s2)

theorem testBit_adderN (n1 n2 n3 n4 n5 n6 n7 n8 a i : ℕ) :
    (adderN n1 n2 n3 n4 n5 n6 n7 n8 a).testBit i =
      adderB (n1.testBit i) (n2.testBit i) (n3.testBit i) (n4.testBit i) (n5.testBit i)
        (n6.testBit i) (n7.testBit i) (n8.testBit i) (a.testBit i) := by
  simp only [adderN, adderB, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]

theorem adderB_spec (n1 n2 n3 n4 n5 n6 n7 n8 a : Bool) :
    adderB n1 n2 n3 n4 n5 n6 n7 n8 a =
      decide ((n1.toNat + n2.toNat + n3.toNat + n4.toNat + n5.toNat + n6.toNat + n7.toNat +
        n8.toNat) = 3 ∨ ((n1.toNat + n2.toNat + n3.toNat + n4.toNat + n5.toNat + n6.toNat +
        n7.toNat + n8.toNat) = 2 ∧ a = true)) := by
  revert n1 n2 n3 n4 n5 n6 n7 n8 a
  decide

/-- One generation of the fast model, on the whole board. Neighbour boards, in the order of
`nbc_eq`: `(-1,-1), (-1,0), (-1,1), (0,-1), (0,1), (1,-1), (1,0), (1,1)`. -/
def lifeN (M : ℕ) : ℕ :=
  adderN (M <<< 483) (M <<< 1) (M >>> 481) (M <<< 482) (M >>> 482) (M <<< 481) (M >>> 1)
    (M >>> 483) M

def fstep (M : ℕ) : Option ℕ :=
  if valid (lifeN M) then some (lifeN M) else none

def go : ℕ → ℕ → Option ℕ
  | 0, M => some M
  | n + 1, M => match fstep M with
    | none => none
    | some M' => go n M'

/-- Population count of the bits below `2 ^ 2 ^ k`. -/
def pc : ℕ → ℕ → ℕ
  | 0, n => n % 2
  | k + 1, n => if n = 0 then 0 else pc k (n % 2 ^ (2 ^ k)) + pc k (n >>> 2 ^ k)

/-- Bit index of a cell. -/
def idx (c : C) : ℕ := (c.1 + 212).toNat + 482 * (c.2 + 212).toNat

/-- Encoding of a list of cells. -/
def enc (L : List C) : ℕ := L.foldr (fun c m => m ||| 2 ^ idx c) 0

/-- The fast board `M` represents the configuration `s`. -/
def Rep (s : Finset C) (M : ℕ) : Prop :=
  valid M = true ∧ ∀ c, c ∈ s ↔ ∃ j, M.testBit j = true ∧ c = dec j

/-! ## Validity -/

theorem testBit_colM (h j : ℕ) :
    (colM h).testBit j = true ↔ ∃ y < h, j = 482 * y ∨ j = 482 * y + 481 := by
  induction h with
  | zero => simp [colM]
  | succ h ih =>
    simp only [colM, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow,
      decide_eq_true_eq]
    constructor
    · rintro ((⟨y, hy, hj⟩) | hj | hj)
      · exact ⟨y, by omega, hj⟩
      · exact ⟨h, by omega, Or.inl hj.symm⟩
      · exact ⟨h, by omega, Or.inr hj.symm⟩
    · rintro ⟨y, hy, hj⟩
      by_cases hyh : y < h
      · exact Or.inl ⟨y, hyh, hj⟩
      · have : y = h := by omega
        subst this
        rcases hj with hj | hj
        · exact Or.inr (Or.inl hj.symm)
        · exact Or.inr (Or.inr hj.symm)

theorem valid_bit {M : ℕ} (hv : valid M = true) {j : ℕ} (hj : M.testBit j = true) :
    482 ≤ j ∧ j < 482 * 481 ∧ j % 482 ≠ 0 ∧ j % 482 ≠ 481 := by
  unfold valid at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨h1, h2⟩, h3⟩ := hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hlt
    have := Nat.testBit_mod_two_pow M 482 j
    rw [h1, Nat.zero_testBit, hj] at this
    simp at this; omega
  · by_contra hlt
    have := Nat.testBit_shiftRight (i := 482 * 481) (j := j - 482 * 481) M
    rw [h2, Nat.zero_testBit, show 482 * 481 + (j - 482 * 481) = j by omega, hj] at this
    exact absurd this (by simp)
  all_goals
    intro hc
    have hcol : (colM 482).testBit j = true :=
      (testBit_colM 482 j).mpr ⟨j / 482, by
        by_contra hlt
        have := Nat.testBit_shiftRight (i := 482 * 481) (j := j - 482 * 481) M
        rw [h2, Nat.zero_testBit, show 482 * 481 + (j - 482 * 481) = j by omega, hj] at this
        exact absurd this (by simp), by omega⟩
    have := Nat.testBit_and M (colM 482) j
    rw [h3, Nat.zero_testBit, hj, hcol] at this
    exact absurd this (by simp)

/-! ## Neighbour boards -/

/-- Bit at an integer index (`false` below `0`). -/
def tbz (M : ℕ) (z : ℤ) : Bool := if z < 0 then false else M.testBit z.toNat

theorem testBit_shr (M k i : ℕ) : (M >>> k).testBit i = tbz M ((i : ℤ) + k) := by
  rw [Nat.testBit_shiftRight, tbz, if_neg (by omega)]
  congr 1; omega

theorem testBit_shl (M k i : ℕ) : (M <<< k).testBit i = tbz M ((i : ℤ) - k) := by
  rw [Nat.testBit_shiftLeft, tbz]
  by_cases h : k ≤ i
  · rw [if_neg (by omega)]; simp only [ge_iff_le, h, decide_true, Bool.true_and]; congr 1; omega
  · rw [if_pos (by omega)]; simp only [ge_iff_le, h, decide_false, Bool.false_and]

theorem dec_eq_iff (i j : ℕ) (dx dy : ℤ) :
    dec i + (dx, dy) = dec j ↔
      ((i % 482 : ℕ) : ℤ) + dx = ((j % 482 : ℕ) : ℤ) ∧ ((i / 482 : ℕ) : ℤ) + dy = ((j / 482 : ℕ) : ℤ) := by
  simp only [dec, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

theorem nb_bit {s : Finset C} {M : ℕ} (h : Rep s M) {i : ℕ} {dx dy : ℤ}
    (hx0 : -1 ≤ dx) (hx1 : dx ≤ 1) :
    tbz M ((i : ℤ) + (dx + 482 * dy)) = decide (dec i + (dx, dy) ∈ s) := by
  obtain ⟨hv, hm⟩ := h
  rw [Bool.eq_iff_iff, decide_eq_true_iff, hm]
  unfold tbz
  by_cases hz : (i : ℤ) + (dx + 482 * dy) < 0
  · rw [if_pos hz]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨j, hj, hd⟩
    have hb := valid_bit hv hj
    rw [dec_eq_iff] at hd
    omega
  · rw [if_neg hz]
    constructor
    · intro hb
      refine ⟨_, hb, ?_⟩
      have := valid_bit hv hb
      rw [dec_eq_iff]
      omega
    · rintro ⟨j, hj, hd⟩
      have hjb := valid_bit hv hj
      rw [dec_eq_iff] at hd
      have : j = ((i : ℤ) + (dx + 482 * dy)).toNat := by omega
      rwa [this] at hj

theorem toNat_decide (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases hp : p <;> simp [hp]

theorem lifeN_bit {s : Finset C} {M : ℕ} (h : Rep s M) {i : ℕ} (hi : i < 482 * 482) :
    (lifeN M).testBit i = decide (dec i ∈ step s) := by
  have e1 := nb_bit h (i := i) (dx := -1) (dy := -1) (by norm_num) (by norm_num)
  have e2 := nb_bit h (i := i) (dx := -1) (dy := 0) (by norm_num) (by norm_num)
  have e3 := nb_bit h (i := i) (dx := -1) (dy := 1) (by norm_num) (by norm_num)
  have e4 := nb_bit h (i := i) (dx := 0) (dy := -1) (by norm_num) (by norm_num)
  have e5 := nb_bit h (i := i) (dx := 0) (dy := 1) (by norm_num) (by norm_num)
  have e6 := nb_bit h (i := i) (dx := 1) (dy := -1) (by norm_num) (by norm_num)
  have e7 := nb_bit h (i := i) (dx := 1) (dy := 0) (by norm_num) (by norm_num)
  have e8 := nb_bit h (i := i) (dx := 1) (dy := 1) (by norm_num) (by norm_num)
  have e0 := nb_bit h (i := i) (dx := 0) (dy := 0) (by norm_num) (by norm_num)
  norm_num at e1 e2 e3 e4 e5 e6 e7 e8 e0
  rw [Prod.mk_zero_zero, add_zero] at e0
  unfold lifeN
  rw [testBit_adderN, testBit_shl, testBit_shl, testBit_shr, testBit_shl, testBit_shr,
    testBit_shl, testBit_shr, testBit_shr]
  have e0' : M.testBit i = decide (dec i ∈ s) := by
    rw [← e0, tbz, if_neg (by omega)]; simp
  rw [show (i : ℤ) - (483 : ℕ) = i + -483 by push_cast; ring,
    show (i : ℤ) - (1 : ℕ) = i + -1 by push_cast; ring,
    show (i : ℤ) + (481 : ℕ) = i + 481 by push_cast; ring,
    show (i : ℤ) - (482 : ℕ) = i + -482 by push_cast; ring,
    show (i : ℤ) + (482 : ℕ) = i + 482 by push_cast; ring,
    show (i : ℤ) - (481 : ℕ) = i + -481 by push_cast; ring,
    show (i : ℤ) + (1 : ℕ) = i + 1 by push_cast; ring,
    show (i : ℤ) + (483 : ℕ) = i + 483 by push_cast; ring]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e0', adderB_spec]
  simp only [toNat_decide]
  rw [decide_eq_decide, mem_step, nbc_eq]
  simp only [decide_eq_true_eq]

/-! ## One step and many steps -/

theorem idx_lt {c : C} (h1 : 0 ≤ c.1 + 212) (h2 : c.1 + 212 < 482) (h3 : 0 ≤ c.2 + 212)
    (h4 : c.2 + 212 < 482) : idx c < 482 * 482 := by
  unfold idx; omega

theorem dec_idx {c : C} (h1 : 0 ≤ c.1 + 212) (h2 : c.1 + 212 < 482) (h3 : 0 ≤ c.2 + 212) :
    dec (idx c) = c := by
  unfold dec idx
  ext <;> simp <;> omega

theorem fstep_rep {s : Finset C} {M N : ℕ} (h : Rep s M) (hs : fstep M = some N) :
    Rep (step s) N := by
  unfold fstep at hs
  split_ifs at hs with hv
  obtain rfl := Option.some.inj hs
  refine ⟨hv, fun c => ⟨fun hc => ?_, ?_⟩⟩
  · have hpos : 0 < nbc s c := by rw [mem_step] at hc; omega
    obtain ⟨d, hd, hcd⟩ := exists_of_nbc_pos hpos
    obtain ⟨j, hj, hcj⟩ := (h.2 _).mp hcd
    have hb := valid_bit h.1 hj
    obtain ⟨hd1, hd2⟩ := offsL_small d hd
    rw [abs_le] at hd1 hd2
    have e1 : c.1 = ((j % 482 : ℕ) : ℤ) - 212 - d.1 := by
      have := congrArg Prod.fst hcj; simp [dec] at this; omega
    have e2 : c.2 = ((j / 482 : ℕ) : ℤ) - 212 - d.2 := by
      have := congrArg Prod.snd hcj; simp [dec] at this; omega
    have ha : 0 ≤ c.1 + 212 := by omega
    have hb' : c.1 + 212 < 482 := by omega
    have hc' : 0 ≤ c.2 + 212 := by omega
    have hd' : c.2 + 212 < 482 := by omega
    refine ⟨idx c, ?_, (dec_idx ha hb' hc').symm⟩
    rw [lifeN_bit h (idx_lt ha hb' hc' hd'), dec_idx ha hb' hc']
    simpa using hc
  · rintro ⟨j, hj, rfl⟩
    have hb := valid_bit hv hj
    rw [lifeN_bit h (by omega)] at hj
    simpa using hj

theorem go_rep : ∀ n {s : Finset C} {M N : ℕ}, Rep s M → go n M = some N → Rep (run s n) N := by
  intro n
  induction n with
  | zero => intro s M N h hg; simp only [go, Option.some.injEq] at hg; subst hg; exact h
  | succ n ih =>
    intro s M N h hg
    simp only [go] at hg
    rcases hs : fstep M with _ | M1
    · rw [hs] at hg; exact absurd hg (by simp)
    · rw [hs] at hg
      rw [show n + 1 = 1 + n by ring, run_add]
      exact ih (fstep_rep h hs) hg

/-! ## Population -/

theorem pc_spec : ∀ k n, pc k n = ∑ i ∈ Finset.range (2 ^ k), (n.testBit i).toNat := by
  intro k
  induction k with
  | zero =>
    intro n
    simp only [pc, pow_zero, Finset.range_one, Finset.sum_singleton, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  | succ k ih =>
    intro n
    unfold pc
    split_ifs with hn
    · subst hn; simp
    · rw [ih, ih, pow_succ, mul_two, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [Nat.testBit_mod_two_pow]
        simp [hi]
      · apply Finset.sum_congr rfl
        intro i _
        rw [Nat.testBit_shiftRight]

theorem dec_inj : Function.Injective dec := by
  intro i j h
  unfold dec at h
  simp only [Prod.mk.injEq] at h
  omega

theorem card_of_rep {s : Finset C} {M : ℕ} (h : Rep s M) : s.card = pc 18 M := by
  have hs : s = ((Finset.range (2 ^ 18)).filter fun i => M.testBit i = true).image dec := by
    ext c
    rw [h.2, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have := valid_bit h.1 hj
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩
  rw [hs, Finset.card_image_of_injective _ dec_inj, Finset.card_filter, pc_spec]
  apply Finset.sum_congr rfl
  intro i _
  cases M.testBit i <;> rfl

/-! ## Explicit configurations -/

theorem testBit_enc (L : List C) (j : ℕ) : (enc L).testBit j = true ↔ ∃ c ∈ L, idx c = j := by
  induction L with
  | nil => simp [enc]
  | cons c L ih =>
    simp only [enc, List.foldr_cons] at *
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_comm

/-- All cells lie in the box. -/
def inside (L : List C) : Bool :=
  L.all fun c => decide (0 ≤ c.1 + 212 ∧ c.1 + 212 < 482 ∧ 0 ≤ c.2 + 212 ∧ c.2 + 212 < 482)

theorem rep_enc {L : List C} (hin : inside L = true) (hv : valid (enc L) = true) :
    Rep L.toFinset (enc L) := by
  refine ⟨hv, fun c => ?_⟩
  unfold inside at hin
  rw [List.all_eq_true] at hin
  rw [List.mem_toFinset]
  constructor
  · intro hc
    have := hin c hc
    simp only [decide_eq_true_eq] at this
    exact ⟨idx c, (testBit_enc L _).mpr ⟨c, hc, rfl⟩, (dec_idx this.1 this.2.1 this.2.2.1).symm⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (testBit_enc L j).mp hj
    have := hin c hc
    simp only [decide_eq_true_eq] at this
    rwa [dec_idx this.1 this.2.1 this.2.2.1]

theorem rep_unique {s t : Finset C} {M : ℕ} (hs : Rep s M) (ht : Rep t M) : s = t := by
  ext c; rw [hs.2, ht.2]

/-! ## Checking a list of populations along a run -/

def goC : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: l, M => pc 18 M == k && match fstep M with
    | none => false
    | some M' => goC l M'

theorem goC_spec : ∀ (l : List ℕ) {s : Finset C} {M : ℕ}, goC l M = true → Rep s M →
    ∀ i (hi : i < l.length), (run s i).card = l[i] := by
  intro l
  induction l with
  | nil => intro s M _ _ i hi; simp at hi
  | cons k l ih =>
    intro s M hg h i hi
    simp only [goC, Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨hk, hg⟩ := hg
    rcases hs : fstep M with _ | M1
    · rw [hs] at hg; exact absurd hg (by simp)
    rw [hs] at hg
    rcases i with _ | i
    · simpa [run_zero, card_of_rep h] using hk
    · have e : run s (i + 1) = run (run s 1) i := by rw [show i + 1 = 1 + i by ring, run_add]
      rw [e]
      simp only [List.getElem_cons_succ]
      exact ih hg (fstep_rep h hs) i (by simpa using hi)

/-! ## Boards determine configurations and conversely -/

theorem testBit_of_rep {s : Finset C} {M : ℕ} (h : Rep s M) (j : ℕ) :
    M.testBit j = true ↔ dec j ∈ s := by
  rw [h.2]
  constructor
  · intro hj; exact ⟨j, hj, rfl⟩
  · rintro ⟨j', hj', he⟩; rwa [dec_inj he]

theorem rep_inj {s : Finset C} {M N : ℕ} (hM : Rep s M) (hN : Rep s N) : M = N := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, testBit_of_rep hM, testBit_of_rep hN]

theorem rep_ne {s t : Finset C} {M N : ℕ} (hs : Rep s M) (ht : Rep t N) (hne : M ≠ N) : s ≠ t := by
  rintro rfl; exact hne (rep_inj hs ht)

theorem go_add : ∀ m n M, go (m + n) M = (go m M).bind (go n) := by
  intro m
  induction m with
  | zero => intro n M; simp [go]
  | succ m ih =>
    intro n M
    rw [show m + 1 + n = (m + n) + 1 by ring]
    show (match fstep M with | none => none | some M' => go (m + n) M') =
      (match fstep M with | none => none | some M' => go m M').bind (go n)
    rcases fstep M with _ | M'
    · rfl
    · exact ih n M'

/-! ## Checking an eventually periodic evolution -/

/-- `go T M0 = some MT`, `go p MT = some MT`, `go q MT ≠ some MT` for `0 < q < p`, and (unless
`T = 0`) the board at `T - 1` does not come back after `p` steps. -/
def stabChk (T p M0 : ℕ) : Bool :=
  match go T M0 with
  | none => false
  | some MT =>
    go p MT == some MT && (List.range p).all (fun q => q == 0 || go q MT != some MT) &&
      (T == 0 || match go (T - 1) M0 with
        | none => false
        | some A => match go p A with
          | none => false
          | some B => B != A)

theorem stabChk_spec {s : Finset C} {M0 T p : ℕ} (h0 : Rep s M0) (hc : stabChk T p M0 = true) :
    run s (T + p) = run s T ∧ (∀ q, 0 < q → q < p → run s (T + q) ≠ run s T) ∧
      (T = 0 ∨ run s (T - 1 + p) ≠ run s (T - 1)) := by
  unfold stabChk at hc
  rcases hT : go T M0 with _ | MT
  · rw [hT] at hc; exact absurd hc (by simp)
  rw [hT] at hc
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨hp, hq⟩, hpre⟩ := hc
  have rT := go_rep T h0 hT
  refine ⟨?_, ?_, ?_⟩
  · have r := go_rep p rT hp
    rw [run_add]; exact rep_unique r rT
  · intro q hq0 hqp
    have hqq : ¬ go q MT = some MT := by
      have := hq q hqp
      rcases this with h | h
      · first | omega | (simp at h; omega)
      · first | exact h | simpa using h
    rcases hg : go q MT with _ | N
    · -- impossible: `go p MT` succeeds and `q < p`
      have := go_add q (p - q) MT
      rw [show q + (p - q) = p by omega, hp, hg] at this
      exact absurd this (by simp)
    · have rq := go_rep q rT hg
      rw [run_add]
      refine rep_ne rq rT ?_
      rintro rfl; exact hqq hg
  · rcases hpre with h | h
    · left; simpa using h
    · right
      rcases hA : go (T - 1) M0 with _ | A
      · simp [hA] at h
      rcases hB : go p A with _ | B
      · simp [hA, hB] at h
      simp only [hA, hB, bne_iff_ne, ne_eq] at h
      have rA := go_rep (T - 1) h0 hA
      have rB := go_rep p rA hB
      rw [run_add]
      exact rep_ne rB rA h

/-! ## Populations of an eventually periodic evolution -/

theorem chk_val {s : Finset C} {M0 : ℕ} {L : List ℕ} (h0 : Rep s M0) (hg : goC L M0 = true)
    (i : ℕ) (hi : i < L.length) : (run s i).card = L.getD i 0 := by
  rw [goC_spec L hg h0 i hi, List.getD_eq_getElem L 0 hi]

theorem chk_card {s : Finset C} {M0 T p : ℕ} {L : List ℕ} (h0 : Rep s M0)
    (hc : stabChk T p M0 = true) (hg : goC L M0 = true) (hlen : T + p ≤ L.length) (hp : 0 < p)
    (t : ℕ) (ht : T ≤ t) : (run s t).card = L.getD (T + (t - T) % p) 0 := by
  rw [(Life.stab_of_eq hp (stabChk_spec h0 hc).1).card_mod t ht]
  exact chk_val h0 hg _ (by have := Nat.mod_lt (t - T) hp; omega)

/-! ## Checking decompositions into translating periodic pieces -/

theorem toFinset_map_add (L : List C) (v : C) : (L.map (· + v)).toFinset = shift v L.toFinset := by
  ext c
  simp only [List.mem_toFinset, List.mem_map, mem_shift]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨c - v, h, by abel⟩

theorem step_of_fstep {L L' : List C} (h1 : inside L = true) (h2 : valid (enc L) = true)
    (h3 : inside L' = true) (h4 : valid (enc L') = true) (h : fstep (enc L) = some (enc L')) :
    step L.toFinset = L'.toFinset :=
  rep_unique (fstep_rep (rep_enc h1 h2) h) (rep_enc h3 h4)

/-- The successor phase of phase `j` (the last one is followed by the translated first one). -/
def nextPh (P : ℕ) (p : PG) (j : ℕ) : List C :=
  if j + 1 < P then p.ph.getD (j + 1) [] else (p.ph.getD 0 []).map (· + p.v)

def pieceChk (P : ℕ) (p : PG) : Bool :=
  p.ph.length == P && decide (0 < P) && p.boundsOK &&
    (List.range P).all fun j =>
      inside (p.ph.getD j []) && valid (enc (p.ph.getD j [])) && inside (nextPh P p j) &&
        valid (enc (nextPh P p j)) && fstep (enc (p.ph.getD j [])) == some (enc (nextPh P p j))

theorem pieceChk_ok {P : ℕ} {p : PG} (h : pieceChk P p = true) : PGok P p := by
  unfold pieceChk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨hl, hP⟩, hb⟩, hj⟩ := h
  have key : ∀ j, j < P → step (p.G j) = (nextPh P p j).toFinset := by
    intro j hjP
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := hj j hjP
    exact step_of_fstep a1 a2 a3 a4 a5
  refine ⟨hl, hP, fun j hj1 => ?_, ?_, hb⟩
  · rw [key j (by omega)]; unfold nextPh; rw [if_pos hj1]; rfl
  · rw [key (P - 1) (by omega)]; unfold nextPh; rw [if_neg (by omega), toFinset_map_add]; rfl

/-- All cells at time `0` of a list of pieces. -/
def cells0 (ps : List PG) : List C := (ps.map fun p => p.ph.getD 0 []).flatten

theorem U_cells0 (ps : List PG) : U (ps.map PG.F) = (cells0 ps).toFinset := by
  rw [cells0, ← U_toFinset, List.map_map]; rfl

/-- `go T` from `M0` reaches exactly the union of the pieces. -/
def decChk (T M0 : ℕ) (ps : List PG) : Bool :=
  inside (cells0 ps) && valid (enc (cells0 ps)) && go T M0 == some (enc (cells0 ps))

theorem decChk_ok {s : Finset C} {T M0 : ℕ} {ps : List PG} (h0 : Rep s M0)
    (h : decChk T M0 ps = true) : run s T = U (ps.map PG.F) := by
  unfold decChk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [U_cells0]
  exact rep_unique (go_rep T h0 h.2) (rep_enc h.1.1 h.1.2)

end Squares.FastG
