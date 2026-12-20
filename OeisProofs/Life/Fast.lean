import OeisProofs.Life.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# A bit-parallel executable model of Life (for kernel evaluation)

The box has `508` columns and `530` rows. Bit `j` of a natural number `M` is the cell
`dec j = (j % 508 - 244, j / 508 - 260)`. A valid board (`valid`) has no live cell in row `0`, in
rows `≥ 529`, or in the columns `0` and `507`.

`lifeN` computes the next generation of all cells at once: the eight neighbour boards are shifts
of `M` by `1, 507, 508, 509` bit positions, and a bit-sliced adder computes the neighbour count
modulo 8. The kernel evaluates the shifts and the bitwise operations with its GMP-accelerated
`Nat` primitives.

* `fstep_rep`/`go_rep`: a successful fast run represents the faithful run `Life.run`.
* `card_of_rep`: `pc 19 M` is the population.
* `rep_enc`: an explicit list of cells is represented by `enc`.
-/

namespace Life.Fast

open Life

/-- The cell of bit `j`. -/
def dec (j : ℕ) : C := (((j % 508 : ℕ) : ℤ) - 244, ((j / 508 : ℕ) : ℤ) - 260)

/-- The bits of columns `0` and `507` in rows `< h`. -/
def colM : ℕ → ℕ
  | 0 => 0
  | h + 1 => colM h ||| (2 ^ (508 * h) ||| 2 ^ (508 * h + 507))

/-- Validity of a board. -/
def valid (M : ℕ) : Bool :=
  M % 2 ^ 508 == 0 && M >>> (508 * 529) == 0 && M &&& colM 530 == 0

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
  adderN (M <<< 509) (M <<< 1) (M >>> 507) (M <<< 508) (M >>> 508) (M <<< 507) (M >>> 1)
    (M >>> 509) M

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
def idx (c : C) : ℕ := (c.1 + 244).toNat + 508 * (c.2 + 260).toNat

/-- Encoding of a list of cells. -/
def enc (L : List C) : ℕ := L.foldr (fun c m => m ||| 2 ^ idx c) 0

/-- The fast board `M` represents the configuration `s`. -/
def Rep (s : Finset C) (M : ℕ) : Prop :=
  valid M = true ∧ ∀ c, c ∈ s ↔ ∃ j, M.testBit j = true ∧ c = dec j

/-! ## Validity -/

theorem testBit_colM (h j : ℕ) :
    (colM h).testBit j = true ↔ ∃ y < h, j = 508 * y ∨ j = 508 * y + 507 := by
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
    508 ≤ j ∧ j < 508 * 529 ∧ j % 508 ≠ 0 ∧ j % 508 ≠ 507 := by
  unfold valid at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨h1, h2⟩, h3⟩ := hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hlt
    have := Nat.testBit_mod_two_pow M 508 j
    rw [h1, Nat.zero_testBit, hj] at this
    simp at this; omega
  · by_contra hlt
    have := Nat.testBit_shiftRight (i := 508 * 529) (j := j - 508 * 529) M
    rw [h2, Nat.zero_testBit, show 508 * 529 + (j - 508 * 529) = j by omega, hj] at this
    exact absurd this (by simp)
  all_goals
    intro hc
    have hcol : (colM 530).testBit j = true :=
      (testBit_colM 530 j).mpr ⟨j / 508, by
        by_contra hlt
        have := Nat.testBit_shiftRight (i := 508 * 529) (j := j - 508 * 529) M
        rw [h2, Nat.zero_testBit, show 508 * 529 + (j - 508 * 529) = j by omega, hj] at this
        exact absurd this (by simp), by omega⟩
    have := Nat.testBit_and M (colM 530) j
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
      ((i % 508 : ℕ) : ℤ) + dx = ((j % 508 : ℕ) : ℤ) ∧ ((i / 508 : ℕ) : ℤ) + dy = ((j / 508 : ℕ) : ℤ) := by
  simp only [dec, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

theorem nb_bit {s : Finset C} {M : ℕ} (h : Rep s M) {i : ℕ} {dx dy : ℤ}
    (hx0 : -1 ≤ dx) (hx1 : dx ≤ 1) :
    tbz M ((i : ℤ) + (dx + 508 * dy)) = decide (dec i + (dx, dy) ∈ s) := by
  obtain ⟨hv, hm⟩ := h
  rw [Bool.eq_iff_iff, decide_eq_true_iff, hm]
  unfold tbz
  by_cases hz : (i : ℤ) + (dx + 508 * dy) < 0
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
      have : j = ((i : ℤ) + (dx + 508 * dy)).toNat := by omega
      rwa [this] at hj

theorem toNat_decide (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases hp : p <;> simp [hp]

theorem lifeN_bit {s : Finset C} {M : ℕ} (h : Rep s M) {i : ℕ} (hi : i < 508 * 530) :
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
  rw [show (i : ℤ) - (509 : ℕ) = i + -509 by push_cast; ring,
    show (i : ℤ) - (1 : ℕ) = i + -1 by push_cast; ring,
    show (i : ℤ) + (507 : ℕ) = i + 507 by push_cast; ring,
    show (i : ℤ) - (508 : ℕ) = i + -508 by push_cast; ring,
    show (i : ℤ) + (508 : ℕ) = i + 508 by push_cast; ring,
    show (i : ℤ) - (507 : ℕ) = i + -507 by push_cast; ring,
    show (i : ℤ) + (1 : ℕ) = i + 1 by push_cast; ring,
    show (i : ℤ) + (509 : ℕ) = i + 509 by push_cast; ring]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e0', adderB_spec]
  simp only [toNat_decide]
  rw [decide_eq_decide, mem_step, nbc_eq]
  simp only [decide_eq_true_eq]

/-! ## One step and many steps -/

theorem idx_lt {c : C} (h1 : 0 ≤ c.1 + 244) (h2 : c.1 + 244 < 508) (h3 : 0 ≤ c.2 + 260)
    (h4 : c.2 + 260 < 530) : idx c < 508 * 530 := by
  unfold idx; omega

theorem dec_idx {c : C} (h1 : 0 ≤ c.1 + 244) (h2 : c.1 + 244 < 508) (h3 : 0 ≤ c.2 + 260) :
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
    have e1 : c.1 = ((j % 508 : ℕ) : ℤ) - 244 - d.1 := by
      have := congrArg Prod.fst hcj; simp [dec] at this; omega
    have e2 : c.2 = ((j / 508 : ℕ) : ℤ) - 260 - d.2 := by
      have := congrArg Prod.snd hcj; simp [dec] at this; omega
    have ha : 0 ≤ c.1 + 244 := by omega
    have hb' : c.1 + 244 < 508 := by omega
    have hc' : 0 ≤ c.2 + 260 := by omega
    have hd' : c.2 + 260 < 530 := by omega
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

theorem card_of_rep {s : Finset C} {M : ℕ} (h : Rep s M) : s.card = pc 19 M := by
  have hs : s = ((Finset.range (2 ^ 19)).filter fun i => M.testBit i = true).image dec := by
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
  L.all fun c => decide (0 ≤ c.1 + 244 ∧ c.1 + 244 < 508 ∧ 0 ≤ c.2 + 260 ∧ c.2 + 260 < 530)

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
  | k :: l, M => pc 19 M == k && match fstep M with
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

end Life.Fast
