import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card

/-!
# Conway's Game of Life on the 8 × 8 torus

Cells are `(row, col) : Fin 8 × Fin 8`; addition in `Fin 8` is modulo 8, so the grid wraps
around in both directions. `tstep s` keeps exactly the cells with 3 live neighbours, or with 2
live neighbours that are alive (B3/S23), among all 64 cells.
-/

namespace Torus8

abbrev TC := Fin 8 × Fin 8

/-- The eight neighbour offsets (`7 = -1` in `Fin 8`). -/
def offs : List TC := [(7, 7), (7, 0), (7, 1), (0, 7), (0, 1), (1, 7), (1, 0), (1, 1)]

def tnbc (s : Finset TC) (c : TC) : ℕ := (offs.map fun d => if c + d ∈ s then 1 else 0).sum

def tstep (s : Finset TC) : Finset TC :=
  Finset.univ.filter fun c => tnbc s c = 3 ∨ (tnbc s c = 2 ∧ c ∈ s)

def trun (s : Finset TC) : ℕ → Finset TC
  | 0 => s
  | n + 1 => tstep (trun s n)

theorem mem_tstep {s : Finset TC} {c : TC} : c ∈ tstep s ↔ tnbc s c = 3 ∨ (tnbc s c = 2 ∧ c ∈ s) := by
  simp [tstep]

theorem trun_add (s : Finset TC) (m n : ℕ) : trun s (m + n) = trun (trun s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc]; simp only [trun]; rw [ih]

/-- Purely periodic: `trun s p = s` gives `trun s (n + p) = trun s n`. -/
theorem trun_periodic {s : Finset TC} {p : ℕ} (h : trun s p = s) (n : ℕ) :
    trun s (n + p) = trun s n := by
  rw [Nat.add_comm, trun_add, h]

theorem trun_mod {s : Finset TC} {p : ℕ} (h : trun s p = s) (n : ℕ) :
    trun s n = trun s (n % p) := by
  conv_lhs => rw [← Nat.mod_add_div n p]
  induction n / p with
  | zero => simp
  | succ k ih => rw [show n % p + p * (k + 1) = (n % p + p * k) + p by rw [Nat.mul_succ, Nat.add_assoc], trun_periodic h, ih]

/-- Number of columns, resp. rows, containing a live cell. -/
def ncols (s : Finset TC) : ℕ := (s.image Prod.snd).card
def nrows (s : Finset TC) : ℕ := (s.image Prod.fst).card

/-- Reflection of the columns `c ↦ k - c`. -/
def mirror (k : Fin 8) (s : Finset TC) : Finset TC := s.image fun c => (c.1, k - c.2)

/-! ## A list implementation for kernel evaluation -/

def univL : List TC := (List.finRange 8).flatMap fun r => (List.finRange 8).map fun c => (r, c)

theorem mem_univL (c : TC) : c ∈ univL := by
  simp [univL, List.mem_flatMap, List.mem_map, List.mem_finRange]

def tnbcL (l : List TC) (c : TC) : ℕ := (offs.map fun d => if c + d ∈ l then 1 else 0).sum

def tstepL (l : List TC) : List TC :=
  univL.filter fun c => tnbcL l c = 3 ∨ (tnbcL l c = 2 ∧ c ∈ l)

def trunL (l : List TC) : ℕ → List TC
  | 0 => l
  | n + 1 => tstepL (trunL l n)

theorem tnbcL_eq (l : List TC) (c : TC) : tnbcL l c = tnbc l.toFinset c := by
  simp only [tnbcL, tnbc, List.mem_toFinset]

theorem tstepL_eq (l : List TC) : (tstepL l).toFinset = tstep l.toFinset := by
  ext c
  simp only [tstepL, List.mem_toFinset, List.mem_filter, mem_tstep, tnbcL_eq, decide_eq_true_eq,
    mem_univL, true_and]

theorem trunL_eq (l : List TC) (n : ℕ) : (trunL l n).toFinset = trun l.toFinset n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [trunL, trun]; rw [tstepL_eq, ih]

/-! ## A 64-bit board for kernel evaluation -/

def idx (c : TC) : ℕ := 8 * c.1.val + c.2.val

/-- The neighbour of bit `i` at offset `(dr, dc)` (`7 = -1`). -/
def nb (B i dr dc : ℕ) : Bool := B.testBit (8 * ((i / 8 + dr) % 8) + (i % 8 + dc) % 8)

def cnt (B i : ℕ) : ℕ :=
  (nb B i 7 7).toNat + (nb B i 7 0).toNat + (nb B i 7 1).toNat + (nb B i 0 7).toNat +
    (nb B i 0 1).toNat + (nb B i 1 7).toNat + (nb B i 1 0).toNat + (nb B i 1 1).toNat

def rule (B i : ℕ) : Bool := cnt B i == 3 || (cnt B i == 2 && B.testBit i)

def orPow (L : List ℕ) : ℕ := L.foldr (fun i acc => acc ||| 2 ^ i) 0

def bstep (B : ℕ) : ℕ := orPow ((List.range 64).filter (rule B))

def brun (B : ℕ) : ℕ → ℕ
  | 0 => B
  | n + 1 => bstep (brun B n)

/-- The board `B` represents `s`. -/
def Rep (s : Finset TC) (B : ℕ) : Prop := B < 2 ^ 64 ∧ ∀ c, c ∈ s ↔ B.testBit (idx c) = true

theorem testBit_orPow (L : List ℕ) (j : ℕ) : (orPow L).testBit j = true ↔ j ∈ L := by
  induction L with
  | nil => simp [orPow]
  | cons i L ih =>
    simp only [orPow, List.foldr_cons] at *
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
    exact or_comm.trans (or_congr eq_comm Iff.rfl)

theorem orPow_lt (L : List ℕ) (h : ∀ i ∈ L, i < 64) : orPow L < 2 ^ 64 := by
  induction L with
  | nil => simp [orPow]
  | cons i L ih =>
    simp only [orPow, List.foldr_cons] at *
    exact Nat.or_lt_two_pow (ih fun j hj => h j (by simp [hj]))
      (Nat.pow_lt_pow_right Nat.one_lt_two (h i (by simp)))

theorem idx_lt (c : TC) : idx c < 64 := by
  unfold idx; have := c.1.isLt; have := c.2.isLt; omega

theorem idx_add (c d : TC) :
    idx (c + d) = 8 * ((idx c / 8 + d.1.val) % 8) + (idx c % 8 + d.2.val) % 8 := by
  have h1 := c.1.isLt; have h2 := c.2.isLt
  simp only [idx, Prod.fst_add, Prod.snd_add, Fin.val_add]
  congr 2 <;> omega

theorem cnt_eq {s : Finset TC} {B : ℕ} (h : Rep s B) (c : TC) : cnt B (idx c) = tnbc s c := by
  have e : ∀ d : TC, (if c + d ∈ s then 1 else 0) = (nb B (idx c) d.1.val d.2.val).toNat := by
    intro d
    rw [nb, ← idx_add]
    by_cases hc : c + d ∈ s
    · rw [if_pos hc, (h.2 _).mp hc]; rfl
    · have : B.testBit (idx (c + d)) = false := by
        cases hb : B.testBit (idx (c + d))
        · rfl
        · exact absurd ((h.2 _).mpr hb) hc
      rw [if_neg hc, this]; rfl
  simp only [tnbc, offs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e]
  simp only [cnt]
  rw [show ((7 : Fin 8) : ℕ) = 7 from rfl, show ((0 : Fin 8) : ℕ) = 0 from rfl,
    show ((1 : Fin 8) : ℕ) = 1 from rfl]
  omega

theorem rep_bstep {s : Finset TC} {B : ℕ} (h : Rep s B) : Rep (tstep s) (bstep B) := by
  refine ⟨orPow_lt _ (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1), fun c => ?_⟩
  rw [bstep, testBit_orPow, List.mem_filter, mem_tstep, rule, cnt_eq h, h.2 c]
  simp [List.mem_range, idx_lt]

theorem rep_brun {s : Finset TC} {B : ℕ} (h : Rep s B) (n : ℕ) : Rep (trun s n) (brun B n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact rep_bstep ih

theorem rep_unique {s t : Finset TC} {B : ℕ} (hs : Rep s B) (ht : Rep t B) : s = t := by
  ext c; rw [hs.2, ht.2]

theorem rep_inj {s : Finset TC} {B B' : ℕ} (h : Rep s B) (h' : Rep s B') : B = B' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 64
  · have e : idx ((⟨j / 8, by omega⟩ : Fin 8), (⟨j % 8, by omega⟩ : Fin 8)) = j := by
      simp only [idx]; omega
    rw [← e, Bool.eq_iff_iff, ← h.2, ← h'.2]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h'.1 (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem rep_ne {s t : Finset TC} {B B' : ℕ} (hs : Rep s B) (ht : Rep t B') (hne : B ≠ B') :
    s ≠ t := by
  rintro rfl; exact hne (rep_inj hs ht)

/-- The live cells of a board, as a list. -/
def cellsOf (B : ℕ) : List TC := univL.filter fun c => B.testBit (idx c)

theorem univL_nodup : univL.Nodup := by decide

theorem rep_cells {s : Finset TC} {B : ℕ} (h : Rep s B) : s = (cellsOf B).toFinset := by
  ext c; simp [cellsOf, mem_univL, h.2 c]

theorem card_rep {s : Finset TC} {B : ℕ} (h : Rep s B) : s.card = (cellsOf B).length := by
  rw [rep_cells h]
  exact List.toFinset_card_of_nodup (univL_nodup.filter _)

/-- Encoding of a list of cells. -/
def encT (L : List TC) : ℕ := orPow (L.map idx)

theorem rep_encT (L : List TC) : Rep L.toFinset (encT L) := by
  refine ⟨orPow_lt _ (fun i hi => ?_), fun c => ?_⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hi; exact idx_lt c
  · rw [encT, testBit_orPow, List.mem_toFinset, List.mem_map]
    constructor
    · intro hc; exact ⟨c, hc, rfl⟩
    · rintro ⟨d, hd, he⟩
      have h1 := c.1.isLt; have h2 := c.2.isLt; have h3 := d.1.isLt; have h4 := d.2.isLt
      have : d = c := by
        simp only [idx] at he
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rwa [← this]

end Torus8
