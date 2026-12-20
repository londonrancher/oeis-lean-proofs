import OeisProofs.Torus8.Basic
import Mathlib.Data.List.GetD

/-!
# Periodic metrics of a periodic evolution on the 8 × 8 torus

* `seqChk f L B`: the values `f (brun B i)` for `i < L.length` are `L`.
* `periodOK L q`: the list `L` (one full period of a sequence) is invariant under rotation by `q`.
* `metric_shift`: if `trun s P = s`, `m n = f(trun s n)`, `L` lists `m 0, …, m (P-1)` and
  `periodOK L q`, then `m (n + q) = m n` for all `n`.
-/

namespace Torus8

theorem brun_bstep (B : ℕ) : ∀ i, brun (bstep B) i = brun B (i + 1) := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih => simp only [brun] at *; rw [ih]

def seqChk (f : ℕ → ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: l, B => f B == k && seqChk f l (bstep B)

theorem seqChk_spec (f : ℕ → ℕ) : ∀ (L : List ℕ) (B : ℕ), seqChk f L B = true →
    ∀ i, i < L.length → f (brun B i) = L.getD i 0 := by
  intro L
  induction L with
  | nil => intro B _ i hi; simp at hi
  | cons k l ih =>
    intro B h i hi
    simp only [seqChk, Bool.and_eq_true, beq_iff_eq] at h
    rcases i with _ | i
    · simpa [brun] using h.1
    · have e : brun B (i + 1) = brun (bstep B) i := by
        clear ih h hi
        induction i generalizing B with
        | zero => rfl
        | succ i ihi => simp only [brun] at *; rw [ihi]
      rw [e, ih _ h.2 i (by simpa using hi)]
      simp

theorem toFinset_map' {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (l : List α) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext x; simp

def popB (B : ℕ) : ℕ := (cellsOf B).length
def colsB (B : ℕ) : ℕ := ((cellsOf B).map Prod.snd).toFinset.card
def rowsB (B : ℕ) : ℕ := ((cellsOf B).map Prod.fst).toFinset.card

theorem pop_rep {s : Finset TC} {B : ℕ} (h : Rep s B) : s.card = popB B := card_rep h
theorem cols_rep {s : Finset TC} {B : ℕ} (h : Rep s B) : ncols s = colsB B := by
  rw [ncols, colsB, rep_cells h, toFinset_map']
theorem rows_rep {s : Finset TC} {B : ℕ} (h : Rep s B) : nrows s = rowsB B := by
  rw [nrows, rowsB, rep_cells h, toFinset_map']

def mirrorCell (k : Fin 8) (c : TC) : TC := (c.1, k - c.2)

theorem mirror_rep {s : Finset TC} {B : ℕ} (h : Rep s B) (k : Fin 8) :
    Rep (mirror k s) (encT ((cellsOf B).map (mirrorCell k))) := by
  have : mirror k s = ((cellsOf B).map (mirrorCell k)).toFinset := by
    rw [mirror, rep_cells h, toFinset_map']; rfl
  rw [this]; exact rep_encT _

/-- Rotation invariance of one period. -/
def periodOK (L : List ℕ) (q : ℕ) : Bool :=
  (List.range L.length).all fun i => L.getD ((i + q) % L.length) 0 == L.getD i 0

theorem metric_mod {s : Finset TC} {P : ℕ} (hP : trun s P = s) (f : Finset TC → ℕ) (n : ℕ) :
    f (trun s n) = f (trun s (n % P)) := by rw [← trun_mod hP]

theorem metric_shift {s : Finset TC} {P q : ℕ} (hP0 : 0 < P) (hP : trun s P = s)
    (f : Finset TC → ℕ) (L : List ℕ) (hL : L.length = P)
    (hv : ∀ i, i < P → f (trun s i) = L.getD i 0) (hq : periodOK L q = true) (n : ℕ) :
    f (trun s (n + q)) = f (trun s n) := by
  rw [metric_mod hP f (n + q), metric_mod hP f n, hv _ (Nat.mod_lt _ hP0), hv _ (Nat.mod_lt _ hP0)]
  unfold periodOK at hq
  rw [List.all_eq_true] at hq
  have := hq (n % P) (List.mem_range.mpr (by rw [hL]; exact Nat.mod_lt _ hP0))
  rw [beq_iff_eq, hL] at this
  rw [← this]
  congr 1
  rw [Nat.add_mod n q P, Nat.add_mod (n % P) q P, Nat.mod_mod]

theorem metric_not_shift {s : Finset TC} {P q : ℕ} (hP0 : 0 < P) (hP : trun s P = s)
    (f : Finset TC → ℕ) (L : List ℕ) (hL : L.length = P)
    (hv : ∀ i, i < P → f (trun s i) = L.getD i 0) (hq : periodOK L q = false) :
    ¬ ∀ n, f (trun s (n + q)) = f (trun s n) := by
  intro h
  unfold periodOK at hq
  rw [List.all_eq_false] at hq
  obtain ⟨i, hi, hne⟩ := hq
  rw [List.mem_range, hL] at hi
  apply hne
  rw [beq_iff_eq, hL, ← hv _ (Nat.mod_lt _ hP0), ← hv i hi, ← metric_mod hP f (i + q), h]

end Torus8
