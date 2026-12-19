import OeisProofs.A358338_ConstantBound.Total
import OeisProofs.A358338_ConstantBound.Deadlock

/-!
# A358338: the deficits at an even record are an arithmetic function of `D`

`U D l` is defined without reference to the walk: `U D 0` is the set of sites `[0, 2 D - 2)`,
and `U D (l + 1)` is the set of sites whose whole backward orbit under the level-`(l + 1)`
source map `srcx D · (l + 1)` stays in the regular range and in `U D l`.

`Sl_eq_U`: at an even record, the sites with deficit `≥ l` are exactly `U D l`.
Consequently the total deficit, and the time of the record, are explicit arithmetic
functions of `D` (`df_sum_U`, `time_exact`).
-/

namespace OeisA358338

open Classical Finset

/-- The level-`l` source map. -/
def srcMap (D l : ℕ) : ℕ → ℕ := fun z => srcx D z l

/-- Arithmetic deficit sets. -/
noncomputable def U (D : ℕ) : ℕ → Finset ℕ
  | 0 => range (2 * D - 2)
  | l + 1 => (range (2 * D - 2)).filter
      (fun x => ∀ j, DomL D (l + 1) ((srcMap D (l + 1))^[j] x) ∧
        (srcMap D (l + 1))^[j] x ∈ U D l)

variable {D T : ℕ}

theorem Sl_zero : Sl D T 0 = range (2 * D - 2) := by
  ext x; rw [mem_Sl, mem_range]; omega

theorem Sl_dom (h : AtRec D T) (l z : ℕ) (hl : 1 ≤ l) (hz : z ∈ Sl D T l) : DomL D l z := by
  rw [mem_Sl] at hz
  have h1 := mem_Icc_of_df h z (by omega)
  rw [mem_Icc] at h1
  obtain ⟨hU, -⟩ := src_df h l z hl hz.2
  have hDD := df_D h
  refine ⟨h1.1, fun he => ?_, hU.2.1⟩
  rw [he] at hz; omega

theorem Sl_src (h : AtRec D T) (l z : ℕ) (hl : 1 ≤ l) (hz : z ∈ Sl D T l) :
    srcMap D l z ∈ Sl D T l := by
  unfold srcMap
  rw [mem_Sl] at hz ⊢
  have := (src_df h l z hl hz.2).2
  refine ⟨?_, this⟩
  by_contra hc
  have := df_big h (srcx D z l) (by omega)
  omega

/-- **The deficit sets are arithmetic.** -/
theorem Sl_eq_U (h : AtRec D T) : ∀ l, Sl D T l = U D l := by
  intro l
  induction l with
  | zero => rw [Sl_zero]; rfl
  | succ l ih =>
    ext x
    show x ∈ Sl D T (l + 1) ↔ x ∈ (range (2 * D - 2)).filter
      (fun x => ∀ j, DomL D (l + 1) ((srcMap D (l + 1))^[j] x) ∧
        (srcMap D (l + 1))^[j] x ∈ U D l)
    rw [mem_filter, mem_range]
    constructor
    · intro hx
      have horb : ∀ j, (srcMap D (l + 1))^[j] x ∈ Sl D T (l + 1) := by
        intro j
        induction j with
        | zero => simpa using hx
        | succ j ihj =>
          rw [Function.iterate_succ_apply']
          exact Sl_src h (l + 1) _ (by omega) ihj
      refine ⟨(mem_Sl.1 hx).1, fun j => ⟨Sl_dom h (l + 1) _ (by omega) (horb j), ?_⟩⟩
      rw [← ih]
      exact Sl_mono l (horb j)
    · rintro ⟨hxr, hxj⟩
      set Z := (range (2 * D - 2)).filter
        (fun x => ∀ j, DomL D (l + 1) ((srcMap D (l + 1))^[j] x) ∧
          (srcMap D (l + 1))^[j] x ∈ U D l) with hZ
      have hxZ : x ∈ Z := by rw [hZ, mem_filter, mem_range]; exact ⟨hxr, hxj⟩
      have hmem : ∀ z ∈ Z, z < 2 * D - 2 ∧ ∀ j, DomL D (l + 1) ((srcMap D (l + 1))^[j] z) ∧
          (srcMap D (l + 1))^[j] z ∈ U D l := by
        intro z hz; rw [hZ, mem_filter, mem_range] at hz; exact hz
      have hres := df_of_closed h (l + 1) (by omega) Z
        (fun z hz => by simpa using ((hmem z hz).2 0).1)
        (fun z hz => by
          have := ((hmem z hz).2 0).2
          simp only [Function.iterate_zero, id_eq] at this
          rw [← ih, mem_Sl] at this
          omega)
        (fun z hz => by
          obtain ⟨-, hzj⟩ := hmem z hz
          rw [hZ, mem_filter, mem_range]
          refine ⟨?_, fun j => ?_⟩
          · have := (hzj 1).1.2.2
            simp only [Function.iterate_one] at this
            unfold srcMap at this
            omega
          · have := hzj (j + 1)
            rw [Function.iterate_succ_apply] at this
            exact this)
        x hxZ
      rw [mem_Sl]
      exact ⟨hxr, hres⟩

/-- **Total deficit is arithmetic.** -/
theorem df_sum_U (h : AtRec D T) :
    ∑ x ∈ range (2 * D - 2), df D T x = ∑ l ∈ Ico 1 (2 * D), (U D l).card := by
  rw [layer_cake h]
  exact sum_congr rfl (fun l _ => by rw [Sl_eq_U h l])

/-- **The time of an even record.** `T = Σ cap D x - Σ_l |U D l|`. -/
theorem time_exact (h : AtRec D T) :
    T + ∑ l ∈ Ico 1 (2 * D), (U D l).card = ∑ x ∈ range (2 * D - 2), cap D x := by
  rw [sum_cap_eq h, df_sum_U h]

end OeisA358338
