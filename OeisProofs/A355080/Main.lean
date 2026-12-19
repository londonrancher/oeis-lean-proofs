import OeisProofs.A355080.Invariant

/-!
# OEIS A355080: Nagy's observation

`a` is A355080 (offset 1), defined in `OeisProofs.A355080.Defs` as a literal transcription of the
OEIS MATLAB program.  COMMENT on the OEIS page: "Tamas Sandor Nagy noticed that the value 1
appears exactly once between the first appearances of any two consecutive record values."

* `matlab_values`, `a_values`: the first 100 terms agree with the OEIS b-file.
* `first_appearance`: for every `R ≥ 1` there is an index `t + 1` with `a (t+1) = R`, all earlier
  terms `< R`, and exactly `R` ones among `a 1, …, a (t+1)`.
* `record_pos_eq`: a record position carrying value `R` is that first appearance.
* `nagy`: between two consecutive record positions `p < q` there is exactly one `m` with
  `a m = 1`.
-/

namespace OeisA355080

open List

theorem matlab_values : matlab 100 =
    [1,1,2,2,1,2,3,3,1,3,2,4,4,3,4,1,2,4,3,5,5,1,5,4,2,5,3,6,6,4,6,5,1,6,2,3,5,6,4,7,7,1,7,2,6,
     7,5,3,4,7,8,8,6,8,1,5,8,7,2,3,8,6,4,7,9,9,8,9,5,1,9,2,6,8,9,7,3,4,5,9,10,10,8,10,1,7,10,6,9,
     2,10,3,8,4,5,10,9,7,11,11] := by
  decide +kernel

/-- `a (i+1)` is also the `i`-th entry of `A355080(max_n)` for every `max_n > i`. -/
theorem a_eq_matlab (N i : ℕ) (hi : i < N) : a (i + 1) = (matlab N).getD i 0 := by
  rw [a_eq N N i hi le_rfl, matlab, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hi]

theorem a_values : (List.range 100).map (fun n => a (n + 1)) =
    [1,1,2,2,1,2,3,3,1,3,2,4,4,3,4,1,2,4,3,5,5,1,5,4,2,5,3,6,6,4,6,5,1,6,2,3,5,6,4,7,7,1,7,2,6,
     7,5,3,4,7,8,8,6,8,1,5,8,7,2,3,8,6,4,7,9,9,8,9,5,1,9,2,6,8,9,7,3,4,5,9,10,10,8,10,1,7,10,6,9,
     2,10,3,8,4,5,10,9,7,11,11] := by
  rw [← matlab_values]
  apply List.ext_getElem
  · simp [matlab, length_L]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [a_eq_matlab 100 i (by simpa using h1), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2]
    rfl

theorem a_one : a 1 = 1 := by
  have := congrArg (fun l => l.getD 0 0) a_values
  simpa using this

/-- First appearance of `R`, with the number of ones up to it. -/
theorem first_appearance (R : ℕ) (hR : 1 ≤ R) :
    ∃ t, a (t + 1) = R ∧ (∀ i < t, a (i + 1) < R) ∧
      ((List.range (t + 1)).map (fun i => a (i + 1))).count 1 = R := by
  obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
  set N := (k + 1) * (k + 1) + 1 with hNdef
  have hkN : k + 1 ≤ N := by
    have : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self _
    omega
  obtain ⟨t, P, B, h⟩ := exists_end N k hkN
  have hb := st_bound h
  have htN : t + 1 ≤ N := by
    have : k * (k + 1) ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_right _ (Nat.le_succ k)
    omega
  obtain ⟨hL, hN, hPl, hlen, hP, hA, hB, hcnt, hnd, h1, hP1⟩ := h
  have hLt : (L N t).length = N + t := length_L N t (by omega)
  -- entries of the finished part
  have hPget : ∀ i (hi : i < t), a (i + 1) = P[i]'(by omega) := by
    intro i hi
    rw [a_eq N t i hi (by omega), hL, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    rfl
  have hhead : a (t + 1) = k + 1 := by
    rw [a_eq N (t + 1) t (by omega) htN, L_succ, getD_step _ _ _ le_rfl (by omega), hL,
      ← hPl, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
    simp
  have hmap : (List.range t).map (fun i => a (i + 1)) = P := by
    apply List.ext_getElem
    · simp [hPl]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact hPget i (by simpa using h1)
  refine ⟨t, hhead, ?_, ?_⟩
  · intro i hi
    rw [hPget i hi]
    have := (hP _ (List.getElem_mem (show i < P.length by omega))).2
    omega
  · rw [List.range_succ, List.map_append, hmap, List.map_singleton, hhead,
      count_append_single, hP1]
    simp at h1
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp at h1 ⊢; simp [h1]
    · have : min k 1 = 1 := by omega
      rw [this] at h1
      have : k + 1 ≠ 1 := by omega
      simp [this, h1]
      omega

/-- `p` is a record position: `a p` exceeds all earlier terms. -/
def IsRecord (p : ℕ) : Prop := 1 ≤ p ∧ ∀ m, 1 ≤ m → m < p → a m < a p

theorem count_range_eq_sum (n : ℕ) :
    ((List.range n).map (fun i => a (i + 1))).count 1 =
      ∑ m ∈ Finset.Ioc 0 n, (if a m = 1 then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, count_append_single, ih,
      Finset.sum_Ioc_succ_top (Nat.zero_le n)]

theorem record_value_pos {p : ℕ} (hp : IsRecord p) : 1 ≤ a p := by
  rcases Nat.lt_or_ge 1 p with h | h
  · have := hp.2 1 le_rfl h; rw [a_one] at this; omega
  · have : p = 1 := by have := hp.1; omega
    subst this; rw [a_one]

/-- If `a (t+1) = R` and all earlier terms are `< R`, then any record with value `R` is at
`t + 1`. -/
theorem record_pos_eq {p t : ℕ} (hp : IsRecord p) (ht : a (t + 1) = a p)
    (hlt : ∀ i < t, a (i + 1) < a p) : p = t + 1 := by
  rcases Nat.lt_trichotomy p (t + 1) with h | h | h
  · obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by have := hp.1; omega⟩
    have := hlt i (by omega); omega
  · exact h
  · have := hp.2 (t + 1) (by omega) h; omega

/-- **Nagy's observation (OEIS A355080).** Between the first appearances of any two
consecutive record values the value `1` appears exactly once. -/
theorem nagy (p q : ℕ) (hp : IsRecord p) (hq : IsRecord q) (hpq : p < q)
    (hcons : ∀ m, p < m → m < q → ¬ IsRecord m) :
    ((Finset.Ioo p q).filter (fun m => a m = 1)).card = 1 := by
  set r := a p with hr
  have hr1 : 1 ≤ r := record_value_pos hp
  obtain ⟨t, ht, hlt, hc⟩ := first_appearance r hr1
  have hpt : p = t + 1 := record_pos_eq hp ht hlt
  obtain ⟨t', ht', hlt', hc'⟩ := first_appearance (r + 1) (by omega)
  have hrec' : IsRecord (t' + 1) := by
    refine ⟨by omega, fun m hm1 hm => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    rw [ht']; exact hlt' i (by omega)
  have hpt' : p < t' + 1 := by
    rcases Nat.lt_trichotomy p (t' + 1) with h | h | h
    · exact h
    · rw [h, ht'] at hr; omega
    · have := hp.2 (t' + 1) (by omega) h; rw [ht'] at this; omega
  have hqt' : q = t' + 1 := by
    rcases Nat.lt_trichotomy q (t' + 1) with h | h | h
    · obtain ⟨i, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by omega⟩
      have h1 := hlt' i (by omega)
      have h2 := hq.2 p hp.1 hpq
      omega
    · exact h
    · exact absurd hrec' (hcons _ hpt' h)
  -- counting
  rw [count_range_eq_sum] at hc hc'
  rw [Finset.card_filter]
  have hIoo : Finset.Ioo p q = Finset.Ioc p t' := by
    ext m; simp; omega
  rw [hIoo]
  have hsplit := Finset.sum_Ioc_consecutive (fun m => if a m = 1 then 1 else 0)
    (Nat.zero_le (t + 1)) (show t + 1 ≤ t' by omega)
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le t')] at hc'
  have hq1 : ¬ a (t' + 1) = 1 := by rw [ht']; omega
  simp only [hq1, ite_false, add_zero] at hc'
  rw [hpt]
  omega

end OeisA355080
