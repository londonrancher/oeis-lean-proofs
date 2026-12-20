import OeisProofs.Rows.Defs

/-!
# Glider-emitting configurations: a stationary period-2 part plus moving pieces

`GliderRow s T S gs`: at generation `T`, `s` has become the union of the pieces `S :: gs`
(common period 4, pairwise separating forever), `S` is stationary with exact period 2, and every
piece of `gs` is nonempty and moves.
-/

namespace Life.Rows

open Life

structure GliderRow (s : Finset C) (T : ℕ) (S : PG) (gs : List PG) : Prop where
  run_eq : run s T = U ((S :: gs).map PG.F)
  ok : ∀ q ∈ S :: gs, PGok 4 q
  sep : (S :: gs).Pairwise (fun p q => sep8 p q = true)
  gl : ∀ q ∈ gs, q.v ≠ 0 ∧ q.ph.getD 0 [] ≠ []
  sv : S.v = 0
  s1 : S.G 1 ≠ S.G 0
  s2 : S.ph.getD 2 [] = S.ph.getD 0 []
  ne : gs ≠ []

theorem PG.F_nonempty {q : PG} (h : q.ph.getD 0 [] ≠ []) : q.F.Nonempty := by
  obtain ⟨c, L, hL⟩ := List.exists_cons_of_ne_nil h
  refine ⟨c, ?_⟩
  show c ∈ (q.ph.getD 0 []).toFinset
  rw [hL]; simp

variable {s : Finset C} {T : ℕ} {S : PG} {gs : List PG}

theorem GliderRow.evolve (h : GliderRow s T S gs) (t : ℕ) :
    run s (T + t) = run S.F t ∪ U (gs.map fun q => run q.F t) := by
  rw [run_add, h.run_eq, decompG_run h.ok h.sep]
  simp only [List.map_cons, List.map_map, U, List.foldr_cons]
  rfl

theorem GliderRow.statPer (h : GliderRow s T S gs) : StatPer s 2 := by
  refine ⟨T, S.F, gs.map fun q => (q.F, q.v), fun t => ?_, ?_, ?_⟩
  · rw [h.evolve, List.map_map]; rfl
  · intro g hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
    exact ⟨(h.gl q hq).1, (h.ok q (List.mem_cons_of_mem _ hq)).run_P,
      PG.F_nonempty (h.gl q hq).2⟩
  · have hS := h.ok S (List.mem_cons_self ..)
    refine ⟨by norm_num, ?_, fun q h1 h2 => ?_⟩
    · rw [hS.run_lt 2 (by norm_num)]
      show (S.ph.getD 2 []).toFinset = (S.ph.getD 0 []).toFinset
      rw [h.s2]
    · obtain rfl : q = 1 := by omega
      rw [hS.run_lt 1 (by norm_num)]
      exact h.s1

theorem GliderRow.not_stab (h : GliderRow s T S gs) : ∀ T' q, ¬ Stab s T' q := by
  intro T' q hq
  obtain ⟨g, gs', rfl⟩ := List.exists_cons_of_ne_nil h.ne
  have hg := h.gl g (List.mem_cons_self ..)
  refine not_stab_of_moving h.ok h.sep (p := g) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    hg.1 (PG.F_nonempty hg.2) T' q ⟨hq.1, fun n hn => ?_⟩
  rw [← h.run_eq, ← run_add, ← run_add, show T + (n + q) = (T + n) + q by ring]
  exact hq.2 _ (by omega)

theorem GliderRow.ncard (h : GliderRow s T S gs) : (Set.range (run s)).ncard = 0 :=
  (range_infinite_of h.not_stab).ncard

end Life.Rows
