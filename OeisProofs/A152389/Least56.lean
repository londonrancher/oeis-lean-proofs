import OeisProofs.A152389.Scan56
import Mathlib.Tactic.IntervalCases

set_option maxRecDepth 100000

/-!
# A152389: a(56) = 246 is the least stabilization time

`StabAt s T`: from generation `T` on, the pattern is a stationary part `S` of some least period
`p` plus finitely many pieces, each translating by a nonzero vector every 4 generations, whose
evolutions together give the pattern at every later time (the shape of `StatPer`, with `T`
fixed). We prove `StabAt (row 56) 246` and that `StabAt (row 56) T` forces `246 ≤ T`.

Idea: if `StabAt (row 56) T`, every live cell at `T` is either in the stationary part (so it is
live at `T + p j` for all `j`, and for large `j` the known gliders have left it, so it is in the
period-2 core) or in a moving piece (so its translates are live forever; for large times they
must ride one of the four known gliders, which pins the cell to that glider's backward track).
So `run (row 56) T ⊆ allow T`, which `escape_before_246` refutes for `T < 246`.
-/

namespace Life.Rows.A56

open Life Rows.FastG

def StabAt (s : Finset C) (T : ℕ) : Prop :=
  ∃ (S : Finset C) (G : List (Finset C × C)) (p : ℕ),
    (∀ t, run s (T + t) = run S t ∪ U (G.map fun g => run g.1 t)) ∧
    (∀ g ∈ G, g.2 ≠ 0 ∧ run g.1 4 = shift g.2 g.1 ∧ g.1.Nonempty) ∧ IsLeastPeriod S p

theorem stabAt_246 : StabAt (row 56) 246 := by
  have h := gliderFacts56
  obtain ⟨T, S, G, h1, h2, h3⟩ := h.statPer
  refine ⟨g56_0.F, gs56.map fun q => (q.F, q.v), 2, fun t => ?_, ?_, ?_⟩
  · rw [h.evolve, List.map_map]; rfl
  · intro g hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
    exact ⟨(h.gl q hq).1, (h.ok q (List.mem_cons_of_mem _ hq)).run_P,
      PG.F_nonempty (h.gl q hq).2⟩
  · have hS := h.ok g56_0 (List.mem_cons_self ..)
    refine ⟨by norm_num, ?_, fun q h1 h2 => ?_⟩
    · rw [hS.run_lt 2 (by norm_num)]
      show (g56_0.ph.getD 2 []).toFinset = (g56_0.ph.getD 0 []).toFinset
      rw [h.s2]
    · obtain rfl : q = 1 := by omega
      rw [hS.run_lt 1 (by norm_num)]
      exact h.s1

/-! ## Escaping a finite set -/

theorem mulv_sub (k : ℕ) (v w : C) : mulv k (v - w) = mulv k v - mulv k w := by
  ext <;> simp [mulv] <;> ring

theorem far (F : Finset C) (y w : C) : ∃ K : ℕ, ∀ k, K ≤ k → w = 0 ∨ y + mulv k w ∉ F := by
  obtain ⟨B, hB⟩ := exists_bound F
  refine ⟨(B + |y.1| + |y.2| + 1).toNat, fun k hk => ?_⟩
  by_cases hw : w = 0
  · exact Or.inl hw
  right
  intro hm
  have hb := hB _ hm
  simp only [mulv, Prod.fst_add, Prod.snd_add] at hb
  have hk' : B + |y.1| + |y.2| + 1 ≤ (k : ℤ) := by omega
  have h1 := abs_nonneg y.1
  have h2 := abs_nonneg y.2
  have hy1 := abs_le.mp (le_refl |y.1|)
  have hy2 := abs_le.mp (le_refl |y.2|)
  rcases hb with ⟨hb1, hb2⟩
  rw [abs_le] at hb1 hb2
  have hw' : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
    by_contra hc; push Not at hc; exact hw (Prod.ext hc.1 hc.2)
  have hk0 : (0 : ℤ) ≤ k := by positivity
  rcases hw' with hw1 | hw2
  · rcases lt_or_gt_of_ne hw1 with hn | hp
    · have : (k : ℤ) * w.1 ≤ -k := by nlinarith
      have := (abs_le.mp (le_refl |y.1|)); linarith [le_abs_self y.1, neg_abs_le y.1]
    · have : (k : ℤ) ≤ k * w.1 := by nlinarith
      linarith [le_abs_self y.1, neg_abs_le y.1]
  · rcases lt_or_gt_of_ne hw2 with hn | hp
    · have : (k : ℤ) * w.2 ≤ -k := by nlinarith
      linarith [le_abs_self y.2, neg_abs_le y.2]
    · have : (k : ℤ) ≤ k * w.2 := by nlinarith
      linarith [le_abs_self y.2, neg_abs_le y.2]

/-! ## Facts about the known pieces at generation 246 -/

def coreL : List C := g56_0.ph.getD 0 [] ++ g56_0.ph.getD 1 []

theorem core_ph : g56_0.ph.getD 2 [] = g56_0.ph.getD 0 [] ∧
    g56_0.ph.getD 3 [] = g56_0.ph.getD 1 [] := by decide

theorem core_run (n : ℕ) : run g56_0.F n ⊆ coreL.toFinset := by
  have hS := gliderFacts56.ok g56_0 (List.mem_cons_self ..)
  rw [hS.run_eq, gliderFacts56.sv, show mulv (n / 4) (0 : C) = 0 by ext <;> simp [mulv], shift_zero]
  intro c hc
  simp only [PG.G, List.mem_toFinset] at hc
  simp only [coreL, List.mem_toFinset, List.mem_append]
  have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (n % 4)
  · exact Or.inl hc
  · exact Or.inr hc
  · exact Or.inl (core_ph.1 ▸ hc)
  · exact Or.inr (core_ph.2 ▸ hc)

theorem gs_ok : ∀ q ∈ gs56, PGok 4 q ∧ q.v ≠ 0 := fun q hq =>
  ⟨gliderFacts56.ok q (List.mem_cons_of_mem _ hq), (gliderFacts56.gl q hq).1⟩

theorem evolve56 (n : ℕ) :
    run (row 56) (246 + n) = run g56_0.F n ∪ U (gs56.map fun q => run q.F n) :=
  gliderFacts56.evolve n

theorem le_sum4 (f : PG → ℕ) {q : PG} (hq : q ∈ gs56) : f q ≤ (gs56.map f).sum := by
  simp only [gs56, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [gs56, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rcases hq with rfl | rfl | rfl | rfl <;> omega

theorem mem_U_map {L : List PG} {f : PG → Finset C} {c : C} (h : c ∈ U (L.map f)) :
    ∃ q ∈ L, c ∈ f q := by
  induction L with
  | nil => simp [U] at h
  | cons a L ih =>
    simp only [List.map_cons, U, List.foldr_cons, Finset.mem_union] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self .., h⟩
    · obtain ⟨q, hq, hc⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hc⟩

theorem mem_U_map' {L : List (Finset C × C)} {f : Finset C × C → Finset C} {g} (hg : g ∈ L) {c : C}
    (h : c ∈ f g) : c ∈ U (L.map f) :=
  subset_U (List.mem_map_of_mem hg) h

/-! ## A cell of a stationary part lies in the core -/

/-- One `K` that works for every known glider and every phase. -/
theorem far_all (x : C) : ∃ K : ℕ, ∀ k, K ≤ k → ∀ q ∈ gs56, ∀ r, r < 4 →
    x + mulv k (0 - q.v) ∉ q.G r := by
  have hq : ∀ q ∈ gs56, ∃ K : ℕ, ∀ k, K ≤ k → ∀ r, r < 4 → x + mulv k (0 - q.v) ∉ q.G r := by
    intro q hq
    obtain ⟨K, hK⟩ := far (q.G 0 ∪ q.G 1 ∪ q.G 2 ∪ q.G 3) x (0 - q.v)
    refine ⟨K, fun k hk r hr hm => ?_⟩
    rcases hK k hk with h0 | h0
    · exact (gs_ok q hq).2 (by simpa using (sub_eq_zero.mp h0).symm)
    · apply h0
      simp only [Finset.mem_union]
      interval_cases r <;> simp_all
  choose! Kf hKf using hq
  refine ⟨(gs56.map Kf).sum, fun k hk q hq r hr => hKf q hq k ?_ r hr⟩
  exact le_trans (le_sum4 Kf hq) hk

theorem stationary_in_core {S : Finset C} {p T : ℕ} (hp : IsLeastPeriod S p)
    (hrun : ∀ t, run S t ⊆ run (row 56) (T + t)) {x : C} (hx : x ∈ S) : x ∈ coreL := by
  obtain ⟨K, hK⟩ := far_all x
  have hper : ∀ j, run S (p * j) = S := by
    intro j; induction j with
    | zero => simp [run_zero]
    | succ j ih => rw [Nat.mul_succ, run_add, ih, hp.2.1]
  set j := 4 * K + 250 with hj
  have hpos := hp.1
  have hmem : x ∈ run (row 56) (T + p * j) := hrun _ (by rw [hper]; exact hx)
  have hge : 246 ≤ T + p * j := by nlinarith
  obtain ⟨n, hn⟩ : ∃ n, T + p * j = 246 + n := ⟨T + p * j - 246, by omega⟩
  have hnK : K ≤ n / 4 := by
    have : 4 * K + 250 ≤ p * j := by nlinarith
    omega
  rw [hn, evolve56, Finset.mem_union] at hmem
  rcases hmem with hc | hc
  · simpa using core_run n hc
  · exfalso
    obtain ⟨q, hq, hc⟩ := mem_U_map hc
    have hok := (gs_ok q hq).1
    rw [hok.run_eq, mem_shift] at hc
    apply hK (n / 4) hnK q hq (n % 4) (Nat.mod_lt _ (by norm_num))
    have e : x + mulv (n / 4) (0 - q.v) = x - mulv (n / 4) q.v := by
      rw [zero_sub]; ext <;> simp [mulv] <;> ring
    rwa [e]

/-! ## A cell of a moving piece lies on a known glider's backward track -/

theorem moving_on_track {T : ℕ} (hT : T < 246) {P : Finset C} {v : C} (hv : v ≠ 0)
    (hP : run P 4 = shift v P) (hrun : ∀ t, run P t ⊆ run (row 56) (T + t)) {x : C}
    (hx : x ∈ P) : ∃ q ∈ gs56, x ∈ trace q T := by
  set r := (T + 2) % 4 with hr
  set e := (246 + r - T) / 4 with he
  have hr4 : r < 4 := Nat.mod_lt _ (by norm_num)
  -- escape from the core
  obtain ⟨Kc, hKc⟩ := far coreL.toFinset x v
  -- escape from each glider unless the velocity matches
  have hq : ∀ q ∈ gs56, ∃ K : ℕ, ∀ k, K ≤ k →
      v - q.v = 0 ∨ (x + mulv e q.v) + mulv k (v - q.v) ∉ q.G r :=
    fun q _ => far (q.G r) (x + mulv e q.v) (v - q.v)
  choose! Kf hKf using hq
  set k := Kc + (gs56.map Kf).sum + e + 70 with hk
  have hmem : x + mulv k v ∈ run (row 56) (T + 4 * k) := by
    apply hrun
    rw [show 4 * k = 4 * k + 0 by ring, run_periodP hP k 0, run_zero, mem_shift]
    simpa using hx
  obtain ⟨n, hn⟩ : ∃ n, T + 4 * k = 246 + n := ⟨T + 4 * k - 246, by omega⟩
  have hn4 : n % 4 = r := by omega
  have hnd : n / 4 = k - e := by omega
  have hke : e ≤ k := by omega
  rw [hn, evolve56, Finset.mem_union] at hmem
  rcases hmem with hc | hc
  · exfalso
    rcases hKc k (by omega) with h0 | h0
    · exact hv h0
    · exact h0 (by simpa using core_run n hc)
  · obtain ⟨q, hqm, hc⟩ := mem_U_map hc
    have hok := (gs_ok q hqm).1
    rw [hok.run_eq, mem_shift, hn4, hnd] at hc
    have hKq : Kf q ≤ k :=
      le_trans (le_sum4 Kf hqm) (by omega)
    have key : x + mulv k v - mulv (k - e) q.v = (x + mulv e q.v) + mulv k (v - q.v) := by
      ext <;> simp [mulv, Nat.cast_sub hke] <;> ring
    rw [key] at hc
    rcases hKf q hqm k hKq with h0 | h0
    · have hvq : v = q.v := sub_eq_zero.mp h0
      refine ⟨q, hqm, ?_⟩
      rw [h0, show mulv k (0 : C) = 0 by ext <;> simp [mulv], add_zero] at hc
      simp only [PG.G, List.mem_toFinset] at hc
      unfold trace
      simp only
      have hm : ((T : ℤ) - 246) / 4 = -(e : ℤ) := by omega
      have hrr : (((T : ℤ) - 246) % 4).toNat = r := by omega
      rw [hm, hrr, List.mem_map]
      refine ⟨_, hc, ?_⟩
      ext <;> simp [mulv] <;> ring
    · exact absurd hc h0

/-- **a(56) is least.** If the row of 56 cells is stabilized at generation `T` in the sense of
`StabAt`, then `T ≥ 246`. -/
theorem stabAt_ge {T : ℕ} (h : StabAt (row 56) T) : 246 ≤ T := by
  by_contra hlt
  push Not at hlt
  obtain ⟨S, G, p, h1, h2, h3⟩ := h
  obtain ⟨c, hc, hnot⟩ := escape_before_246 T hlt
  apply hnot
  have h0 := h1 0
  rw [Nat.add_zero, run_zero] at h0
  rw [h0, Finset.mem_union] at hc
  simp only [allow, List.mem_append]
  rcases hc with hc | hc
  · have := stationary_in_core h3 (fun t => by rw [h1 t]; exact Finset.subset_union_left) hc
    simp only [coreL, List.mem_append] at this
    rcases this with h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · have hc' : ∃ g ∈ G, c ∈ run g.1 0 := by
      obtain ⟨A, hA, hcA⟩ : ∃ A ∈ G.map (fun g => run g.1 0), c ∈ A := by
        clear h0 h1 h2 hnot
        induction G with
        | nil => simp [U] at hc
        | cons a L ih =>
          simp only [List.map_cons, U, List.foldr_cons, Finset.mem_union] at hc
          rcases hc with hc | hc
          · exact ⟨_, List.mem_cons_self .., hc⟩
          · obtain ⟨A, hA, hcA⟩ := ih hc
            exact ⟨A, List.mem_cons_of_mem _ hA, hcA⟩
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hA
      exact ⟨g, hg, hcA⟩
    obtain ⟨g, hg, hcg⟩ := hc'
    rw [run_zero] at hcg
    obtain ⟨hv, hP, -⟩ := h2 g hg
    obtain ⟨q, hq, hqt⟩ := moving_on_track hlt hv hP
      (fun t => by rw [h1 t]; exact fun y hy => Finset.mem_union_right _ (mem_U_map' hg hy)) hcg
    simp only [gs56, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inr hqt)))
    · exact Or.inl (Or.inl (Or.inr hqt))
    · exact Or.inl (Or.inr hqt)
    · exact Or.inr hqt

/-- **A152389, a(56) = 246.** The row of 56 cells is stabilized (in the sense of `StabAt`) at
generation 246 and at no earlier generation. -/
theorem a152389_56_least : StabAt (row 56) 246 ∧ ∀ T, StabAt (row 56) T → 246 ≤ T :=
  ⟨stabAt_246, fun _ h => stabAt_ge h⟩

end Life.Rows.A56

#print axioms Life.Rows.A56.a152389_56_least
