import OeisProofs.A322567.S1_9.Compute

/-!
# A322567: the highway formula (generic part)

`formula_core`: `a(m + 39) = a(m) + 13` for all `m ≥ 255120`; `sharp_core`: it fails at
`m = 255119`. Proof: the kernel computation `runAll_eq` checks the formula on `[255120, 256136]` and
shows that at time 256136 the colours of the tiles in the cells of the half-plane
`0 ≤ 1 x + 1 y` (relative to the ant's cell) form the canonical pattern `pat`; the
canonical computations `canon_*` and the generic highway lemma `Tiling.highway` carry this to
all later times.
-/

namespace OeisA322567.S1_9

open Tiling

/-- The faithful run. -/
def S (n : ℕ) : Ant := run tr start n

theorem S_succ (n : ℕ) : S (n + 1) = step tr (S n) := rfl

theorem S_add (n m : ℕ) : run tr (S n) m = S (n + m) := by
  rw [S, S, run_add]

theorem rep0 : Rep B1 start e0 := rep_init B1 1 9 (by decide) (by decide) (by decide)

/-- The canonical highway data. -/
theorem hdata : HighwayData tr (fun c => AB c = true) H0 39 (1, 1) where
  forward := by
    intro c hc
    simp only [AB, decide_eq_true_eq, Prod.fst_add, Prod.snd_add] at hc ⊢
    omega
  p0 := rfl
  traj := trajOK_spec tr AB 39 H0 canon_traj
  pP := canon_end.1
  tP := by rw [canon_end.2.1]; rfl
  dP := by rw [canon_end.2.2.1]; rfl
  agree := agree_of_filter canon_agree

/-- Everything the computation certifies, in terms of the faithful run. -/
theorem facts :
    (S 255119).blk.card = 4249 ∧ (S 255158).blk.card = 4260 ∧
      (∀ j ≤ 1016, (S (255120 + j + 39)).blk.card = (S (255120 + j)).blk.card + 13) ∧
      Equiv (reg (fun c => AB c = true) (12, 27)) (S 256136) (shift (12, 27) H0) := by
  have h := runAll_eq
  unfold runAll at h
  rcases h2 : go B1 tr 39 E128 with _ | e2
  · simp [h2] at h
  simp only [h2] at h
  rcases h3 : go B1 tr 1 E128 with _ | f1
  · simp [h3] at h
  rcases h4 : go B1 tr 1 e2 with _ | f2
  · simp [h3, h4] at h
  simp only [h3, h4] at h
  rcases h7 : go B1 tr 1016 f1 with _ | hh
  · simp [h7] at h
  simp only [h7] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hc1, hc2⟩, hgc, ⟨⟨⟨hpx, hpy⟩, ht⟩, hd⟩, hreg⟩ := h
  have r1 : Rep B1 (S 255119) E128 := by
    have c1 : Rep B1 (S 2000) E1 := go_rep 2000 rep0 chunk1
    have c2 : Rep B1 (S 4000) E2 := by
      have := go_rep 2000 c1 chunk2; rwa [S_add] at this
    have c3 : Rep B1 (S 6000) E3 := by
      have := go_rep 2000 c2 chunk3; rwa [S_add] at this
    have c4 : Rep B1 (S 8000) E4 := by
      have := go_rep 2000 c3 chunk4; rwa [S_add] at this
    have c5 : Rep B1 (S 10000) E5 := by
      have := go_rep 2000 c4 chunk5; rwa [S_add] at this
    have c6 : Rep B1 (S 12000) E6 := by
      have := go_rep 2000 c5 chunk6; rwa [S_add] at this
    have c7 : Rep B1 (S 14000) E7 := by
      have := go_rep 2000 c6 chunk7; rwa [S_add] at this
    have c8 : Rep B1 (S 16000) E8 := by
      have := go_rep 2000 c7 chunk8; rwa [S_add] at this
    have c9 : Rep B1 (S 18000) E9 := by
      have := go_rep 2000 c8 chunk9; rwa [S_add] at this
    have c10 : Rep B1 (S 20000) E10 := by
      have := go_rep 2000 c9 chunk10; rwa [S_add] at this
    have c11 : Rep B1 (S 22000) E11 := by
      have := go_rep 2000 c10 chunk11; rwa [S_add] at this
    have c12 : Rep B1 (S 24000) E12 := by
      have := go_rep 2000 c11 chunk12; rwa [S_add] at this
    have c13 : Rep B1 (S 26000) E13 := by
      have := go_rep 2000 c12 chunk13; rwa [S_add] at this
    have c14 : Rep B1 (S 28000) E14 := by
      have := go_rep 2000 c13 chunk14; rwa [S_add] at this
    have c15 : Rep B1 (S 30000) E15 := by
      have := go_rep 2000 c14 chunk15; rwa [S_add] at this
    have c16 : Rep B1 (S 32000) E16 := by
      have := go_rep 2000 c15 chunk16; rwa [S_add] at this
    have c17 : Rep B1 (S 34000) E17 := by
      have := go_rep 2000 c16 chunk17; rwa [S_add] at this
    have c18 : Rep B1 (S 36000) E18 := by
      have := go_rep 2000 c17 chunk18; rwa [S_add] at this
    have c19 : Rep B1 (S 38000) E19 := by
      have := go_rep 2000 c18 chunk19; rwa [S_add] at this
    have c20 : Rep B1 (S 40000) E20 := by
      have := go_rep 2000 c19 chunk20; rwa [S_add] at this
    have c21 : Rep B1 (S 42000) E21 := by
      have := go_rep 2000 c20 chunk21; rwa [S_add] at this
    have c22 : Rep B1 (S 44000) E22 := by
      have := go_rep 2000 c21 chunk22; rwa [S_add] at this
    have c23 : Rep B1 (S 46000) E23 := by
      have := go_rep 2000 c22 chunk23; rwa [S_add] at this
    have c24 : Rep B1 (S 48000) E24 := by
      have := go_rep 2000 c23 chunk24; rwa [S_add] at this
    have c25 : Rep B1 (S 50000) E25 := by
      have := go_rep 2000 c24 chunk25; rwa [S_add] at this
    have c26 : Rep B1 (S 52000) E26 := by
      have := go_rep 2000 c25 chunk26; rwa [S_add] at this
    have c27 : Rep B1 (S 54000) E27 := by
      have := go_rep 2000 c26 chunk27; rwa [S_add] at this
    have c28 : Rep B1 (S 56000) E28 := by
      have := go_rep 2000 c27 chunk28; rwa [S_add] at this
    have c29 : Rep B1 (S 58000) E29 := by
      have := go_rep 2000 c28 chunk29; rwa [S_add] at this
    have c30 : Rep B1 (S 60000) E30 := by
      have := go_rep 2000 c29 chunk30; rwa [S_add] at this
    have c31 : Rep B1 (S 62000) E31 := by
      have := go_rep 2000 c30 chunk31; rwa [S_add] at this
    have c32 : Rep B1 (S 64000) E32 := by
      have := go_rep 2000 c31 chunk32; rwa [S_add] at this
    have c33 : Rep B1 (S 66000) E33 := by
      have := go_rep 2000 c32 chunk33; rwa [S_add] at this
    have c34 : Rep B1 (S 68000) E34 := by
      have := go_rep 2000 c33 chunk34; rwa [S_add] at this
    have c35 : Rep B1 (S 70000) E35 := by
      have := go_rep 2000 c34 chunk35; rwa [S_add] at this
    have c36 : Rep B1 (S 72000) E36 := by
      have := go_rep 2000 c35 chunk36; rwa [S_add] at this
    have c37 : Rep B1 (S 74000) E37 := by
      have := go_rep 2000 c36 chunk37; rwa [S_add] at this
    have c38 : Rep B1 (S 76000) E38 := by
      have := go_rep 2000 c37 chunk38; rwa [S_add] at this
    have c39 : Rep B1 (S 78000) E39 := by
      have := go_rep 2000 c38 chunk39; rwa [S_add] at this
    have c40 : Rep B1 (S 80000) E40 := by
      have := go_rep 2000 c39 chunk40; rwa [S_add] at this
    have c41 : Rep B1 (S 82000) E41 := by
      have := go_rep 2000 c40 chunk41; rwa [S_add] at this
    have c42 : Rep B1 (S 84000) E42 := by
      have := go_rep 2000 c41 chunk42; rwa [S_add] at this
    have c43 : Rep B1 (S 86000) E43 := by
      have := go_rep 2000 c42 chunk43; rwa [S_add] at this
    have c44 : Rep B1 (S 88000) E44 := by
      have := go_rep 2000 c43 chunk44; rwa [S_add] at this
    have c45 : Rep B1 (S 90000) E45 := by
      have := go_rep 2000 c44 chunk45; rwa [S_add] at this
    have c46 : Rep B1 (S 92000) E46 := by
      have := go_rep 2000 c45 chunk46; rwa [S_add] at this
    have c47 : Rep B1 (S 94000) E47 := by
      have := go_rep 2000 c46 chunk47; rwa [S_add] at this
    have c48 : Rep B1 (S 96000) E48 := by
      have := go_rep 2000 c47 chunk48; rwa [S_add] at this
    have c49 : Rep B1 (S 98000) E49 := by
      have := go_rep 2000 c48 chunk49; rwa [S_add] at this
    have c50 : Rep B1 (S 100000) E50 := by
      have := go_rep 2000 c49 chunk50; rwa [S_add] at this
    have c51 : Rep B1 (S 102000) E51 := by
      have := go_rep 2000 c50 chunk51; rwa [S_add] at this
    have c52 : Rep B1 (S 104000) E52 := by
      have := go_rep 2000 c51 chunk52; rwa [S_add] at this
    have c53 : Rep B1 (S 106000) E53 := by
      have := go_rep 2000 c52 chunk53; rwa [S_add] at this
    have c54 : Rep B1 (S 108000) E54 := by
      have := go_rep 2000 c53 chunk54; rwa [S_add] at this
    have c55 : Rep B1 (S 110000) E55 := by
      have := go_rep 2000 c54 chunk55; rwa [S_add] at this
    have c56 : Rep B1 (S 112000) E56 := by
      have := go_rep 2000 c55 chunk56; rwa [S_add] at this
    have c57 : Rep B1 (S 114000) E57 := by
      have := go_rep 2000 c56 chunk57; rwa [S_add] at this
    have c58 : Rep B1 (S 116000) E58 := by
      have := go_rep 2000 c57 chunk58; rwa [S_add] at this
    have c59 : Rep B1 (S 118000) E59 := by
      have := go_rep 2000 c58 chunk59; rwa [S_add] at this
    have c60 : Rep B1 (S 120000) E60 := by
      have := go_rep 2000 c59 chunk60; rwa [S_add] at this
    have c61 : Rep B1 (S 122000) E61 := by
      have := go_rep 2000 c60 chunk61; rwa [S_add] at this
    have c62 : Rep B1 (S 124000) E62 := by
      have := go_rep 2000 c61 chunk62; rwa [S_add] at this
    have c63 : Rep B1 (S 126000) E63 := by
      have := go_rep 2000 c62 chunk63; rwa [S_add] at this
    have c64 : Rep B1 (S 128000) E64 := by
      have := go_rep 2000 c63 chunk64; rwa [S_add] at this
    have c65 : Rep B1 (S 130000) E65 := by
      have := go_rep 2000 c64 chunk65; rwa [S_add] at this
    have c66 : Rep B1 (S 132000) E66 := by
      have := go_rep 2000 c65 chunk66; rwa [S_add] at this
    have c67 : Rep B1 (S 134000) E67 := by
      have := go_rep 2000 c66 chunk67; rwa [S_add] at this
    have c68 : Rep B1 (S 136000) E68 := by
      have := go_rep 2000 c67 chunk68; rwa [S_add] at this
    have c69 : Rep B1 (S 138000) E69 := by
      have := go_rep 2000 c68 chunk69; rwa [S_add] at this
    have c70 : Rep B1 (S 140000) E70 := by
      have := go_rep 2000 c69 chunk70; rwa [S_add] at this
    have c71 : Rep B1 (S 142000) E71 := by
      have := go_rep 2000 c70 chunk71; rwa [S_add] at this
    have c72 : Rep B1 (S 144000) E72 := by
      have := go_rep 2000 c71 chunk72; rwa [S_add] at this
    have c73 : Rep B1 (S 146000) E73 := by
      have := go_rep 2000 c72 chunk73; rwa [S_add] at this
    have c74 : Rep B1 (S 148000) E74 := by
      have := go_rep 2000 c73 chunk74; rwa [S_add] at this
    have c75 : Rep B1 (S 150000) E75 := by
      have := go_rep 2000 c74 chunk75; rwa [S_add] at this
    have c76 : Rep B1 (S 152000) E76 := by
      have := go_rep 2000 c75 chunk76; rwa [S_add] at this
    have c77 : Rep B1 (S 154000) E77 := by
      have := go_rep 2000 c76 chunk77; rwa [S_add] at this
    have c78 : Rep B1 (S 156000) E78 := by
      have := go_rep 2000 c77 chunk78; rwa [S_add] at this
    have c79 : Rep B1 (S 158000) E79 := by
      have := go_rep 2000 c78 chunk79; rwa [S_add] at this
    have c80 : Rep B1 (S 160000) E80 := by
      have := go_rep 2000 c79 chunk80; rwa [S_add] at this
    have c81 : Rep B1 (S 162000) E81 := by
      have := go_rep 2000 c80 chunk81; rwa [S_add] at this
    have c82 : Rep B1 (S 164000) E82 := by
      have := go_rep 2000 c81 chunk82; rwa [S_add] at this
    have c83 : Rep B1 (S 166000) E83 := by
      have := go_rep 2000 c82 chunk83; rwa [S_add] at this
    have c84 : Rep B1 (S 168000) E84 := by
      have := go_rep 2000 c83 chunk84; rwa [S_add] at this
    have c85 : Rep B1 (S 170000) E85 := by
      have := go_rep 2000 c84 chunk85; rwa [S_add] at this
    have c86 : Rep B1 (S 172000) E86 := by
      have := go_rep 2000 c85 chunk86; rwa [S_add] at this
    have c87 : Rep B1 (S 174000) E87 := by
      have := go_rep 2000 c86 chunk87; rwa [S_add] at this
    have c88 : Rep B1 (S 176000) E88 := by
      have := go_rep 2000 c87 chunk88; rwa [S_add] at this
    have c89 : Rep B1 (S 178000) E89 := by
      have := go_rep 2000 c88 chunk89; rwa [S_add] at this
    have c90 : Rep B1 (S 180000) E90 := by
      have := go_rep 2000 c89 chunk90; rwa [S_add] at this
    have c91 : Rep B1 (S 182000) E91 := by
      have := go_rep 2000 c90 chunk91; rwa [S_add] at this
    have c92 : Rep B1 (S 184000) E92 := by
      have := go_rep 2000 c91 chunk92; rwa [S_add] at this
    have c93 : Rep B1 (S 186000) E93 := by
      have := go_rep 2000 c92 chunk93; rwa [S_add] at this
    have c94 : Rep B1 (S 188000) E94 := by
      have := go_rep 2000 c93 chunk94; rwa [S_add] at this
    have c95 : Rep B1 (S 190000) E95 := by
      have := go_rep 2000 c94 chunk95; rwa [S_add] at this
    have c96 : Rep B1 (S 192000) E96 := by
      have := go_rep 2000 c95 chunk96; rwa [S_add] at this
    have c97 : Rep B1 (S 194000) E97 := by
      have := go_rep 2000 c96 chunk97; rwa [S_add] at this
    have c98 : Rep B1 (S 196000) E98 := by
      have := go_rep 2000 c97 chunk98; rwa [S_add] at this
    have c99 : Rep B1 (S 198000) E99 := by
      have := go_rep 2000 c98 chunk99; rwa [S_add] at this
    have c100 : Rep B1 (S 200000) E100 := by
      have := go_rep 2000 c99 chunk100; rwa [S_add] at this
    have c101 : Rep B1 (S 202000) E101 := by
      have := go_rep 2000 c100 chunk101; rwa [S_add] at this
    have c102 : Rep B1 (S 204000) E102 := by
      have := go_rep 2000 c101 chunk102; rwa [S_add] at this
    have c103 : Rep B1 (S 206000) E103 := by
      have := go_rep 2000 c102 chunk103; rwa [S_add] at this
    have c104 : Rep B1 (S 208000) E104 := by
      have := go_rep 2000 c103 chunk104; rwa [S_add] at this
    have c105 : Rep B1 (S 210000) E105 := by
      have := go_rep 2000 c104 chunk105; rwa [S_add] at this
    have c106 : Rep B1 (S 212000) E106 := by
      have := go_rep 2000 c105 chunk106; rwa [S_add] at this
    have c107 : Rep B1 (S 214000) E107 := by
      have := go_rep 2000 c106 chunk107; rwa [S_add] at this
    have c108 : Rep B1 (S 216000) E108 := by
      have := go_rep 2000 c107 chunk108; rwa [S_add] at this
    have c109 : Rep B1 (S 218000) E109 := by
      have := go_rep 2000 c108 chunk109; rwa [S_add] at this
    have c110 : Rep B1 (S 220000) E110 := by
      have := go_rep 2000 c109 chunk110; rwa [S_add] at this
    have c111 : Rep B1 (S 222000) E111 := by
      have := go_rep 2000 c110 chunk111; rwa [S_add] at this
    have c112 : Rep B1 (S 224000) E112 := by
      have := go_rep 2000 c111 chunk112; rwa [S_add] at this
    have c113 : Rep B1 (S 226000) E113 := by
      have := go_rep 2000 c112 chunk113; rwa [S_add] at this
    have c114 : Rep B1 (S 228000) E114 := by
      have := go_rep 2000 c113 chunk114; rwa [S_add] at this
    have c115 : Rep B1 (S 230000) E115 := by
      have := go_rep 2000 c114 chunk115; rwa [S_add] at this
    have c116 : Rep B1 (S 232000) E116 := by
      have := go_rep 2000 c115 chunk116; rwa [S_add] at this
    have c117 : Rep B1 (S 234000) E117 := by
      have := go_rep 2000 c116 chunk117; rwa [S_add] at this
    have c118 : Rep B1 (S 236000) E118 := by
      have := go_rep 2000 c117 chunk118; rwa [S_add] at this
    have c119 : Rep B1 (S 238000) E119 := by
      have := go_rep 2000 c118 chunk119; rwa [S_add] at this
    have c120 : Rep B1 (S 240000) E120 := by
      have := go_rep 2000 c119 chunk120; rwa [S_add] at this
    have c121 : Rep B1 (S 242000) E121 := by
      have := go_rep 2000 c120 chunk121; rwa [S_add] at this
    have c122 : Rep B1 (S 244000) E122 := by
      have := go_rep 2000 c121 chunk122; rwa [S_add] at this
    have c123 : Rep B1 (S 246000) E123 := by
      have := go_rep 2000 c122 chunk123; rwa [S_add] at this
    have c124 : Rep B1 (S 248000) E124 := by
      have := go_rep 2000 c123 chunk124; rwa [S_add] at this
    have c125 : Rep B1 (S 250000) E125 := by
      have := go_rep 2000 c124 chunk125; rwa [S_add] at this
    have c126 : Rep B1 (S 252000) E126 := by
      have := go_rep 2000 c125 chunk126; rwa [S_add] at this
    have c127 : Rep B1 (S 254000) E127 := by
      have := go_rep 2000 c126 chunk127; rwa [S_add] at this
    have c128 : Rep B1 (S 255119) E128 := by
      have := go_rep 1119 c127 chunk128; rwa [S_add] at this
    exact c128
  have r2 : Rep B1 (S 255158) e2 := by
    have := go_rep 39 r1 h2; rwa [S_add] at this
  have r3 : Rep B1 (S 255120) f1 := by
    have := go_rep 1 r1 h3; rwa [S_add] at this
  have r4 : Rep B1 (S 255159) f2 := by
    have := go_rep 1 r2 h4; rwa [S_add] at this
  have r7 : Rep B1 (S 256136) hh := by
    have := go_rep 1016 r3 h7; rwa [S_add] at this
  have c_of : ∀ {s : Ant} {e : FS}, Rep B1 s e → s.blk.card = e.c := by
    intro s e hr; exact hr.2.2.2.2.2.2.1.symm
  refine ⟨by rw [c_of r1, hc1], by rw [c_of r2, hc2], ?_, ?_⟩
  · intro j hj
    obtain ⟨a, b, ra, rb, hab⟩ := go2_spec 1016 hgc r3 r4 j hj
    rw [S_add] at ra rb
    have e : 255159 + j = 255120 + j + 39 := by ring
    rw [e] at rb
    simp only [okC, beq_iff_eq] at hab
    rw [c_of ra, c_of rb, hab]
  · have hp : (S 256136).p = (12, 27) := by
      rw [r7.2.2.1, hpx, hpy]; rfl
    refine ⟨by rw [hp]; simp [shift, H0], by rw [r7.2.2.2.1, ht]; rfl,
      by rw [r7.2.2.2.2.2.1, hd]; rfl, ?_⟩
    have := agree_of_checkReg 6 8 r7 hreg (by decide) (by decide) (by
      intro c _ h1 h2 h3 h4; simp only [B1] at *; omega)
    rw [hp] at this
    exact this

/-- The highway: from time 256136 on. -/
theorem highway_S : ∀ n, 256136 ≤ n →
    ((S (n + 39)).blk.card : ℤ) = (S n).blk.card + 13 ∧
      (S (n + 39)).p = (S n).p + (1, 1) := by
  intro n hn
  have := highway S hdata S_succ 256136 (12, 27) facts.2.2.2 (by norm_num) n hn
  rw [canon_end.2.2.2.1, canon_end.2.2.2.2] at this
  exact ⟨by rw [this.1]; norm_num, this.2⟩

/-- The formula for all `m ≥ 255120`. -/
theorem formula_core (m : ℕ) (hm : 255120 ≤ m) : (S (m + 39)).blk.card = (S m).blk.card + 13 := by
  by_cases h : m ≤ 256136
  · obtain ⟨j, rfl⟩ : ∃ j, m = 255120 + j := ⟨m - 255120, by omega⟩
    exact facts.2.2.1 j (by omega)
  · have := (highway_S m (by omega)).1
    exact_mod_cast this

/-- The formula fails at `m = 255119`. -/
theorem sharp_core : (S 255119).blk.card = 4249 ∧ (S (255119 + 39)).blk.card = 4260 ∧
    (S (255119 + 39)).blk.card ≠ (S 255119).blk.card + 13 := by
  rw [show 255119 + 39 = 255158 from rfl, facts.1, facts.2.1]
  norm_num

end OeisA322567.S1_9
