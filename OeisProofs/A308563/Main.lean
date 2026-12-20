import OeisProofs.A308563.C1
import OeisProofs.A308563.C2
import OeisProofs.A308563.C3
import OeisProofs.A308563.C4
import OeisProofs.A308563.C5
import OeisProofs.A308563.C6
import OeisProofs.A308563.C7
import OeisProofs.A308563.C8
import OeisProofs.A308563.C9
import OeisProofs.A308563.C10
import OeisProofs.A308563.C11
import OeisProofs.A308563.C12

/-!
# A308563: the 3D Langton's ant passes through the origin exactly 13 times

OEIS A308563 ("Langton's ant on a three-dimensional grid: iterations where the ant passes
through the origin", keyword fini, full). DATA: 0, 4, 8, 18, 130, 2206, 4326, 4650, 16344,
16814, 47942, 48000, 49928. COMMENTS: "The sequence is finite, with 49928 being the last term."
"The ant never reaches the origin again after that, since it starts building a highway pattern
at iteration 93475."

`a308563_complete`: the ant (A325953's model, `OeisProofs/A325953`) is at the origin after `n` moves
iff `n` is one of the 13 terms. Proof: time-aware kernel scans of the fast model between the
certified checkpoints of `OeisProofs/A325953` (files `C1` … `C12`) up to time 93475, a short scan up to
94161, and after that the highway: from time 94161 + 28k on, the ant stays in the half-space
`z ≥ 18 + k`.
-/

namespace OeisA325953

open Langton3

theorem origin_iff {n : ℕ} {a : FS3} (ra : Rep3 B3 (S n) a) (hok : okO n a = true) :
    (S n).p = 0 ↔ n ∈ a308563 := by
  simp only [okO, beq_iff_eq] at hok
  rw [ra.2.2.2.1, ← List.contains_iff_mem, ← hok]
  simp only [Box3.cell, B3, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Bool.and_eq_true,
    beq_iff_eq]
  omega

/-- From 93475 to 94161. -/
theorem scan_c13 : scan3 okO 686 93475 E12 = true := by decide +kernel

/-- On the highway the ant stays above `z = 18 + k`. -/
theorem z_large (k j : ℕ) (hj : j < 28) : (18 : ℤ) + k ≤ (S (94161 + 28 * k + j)).p.2.2 := by
  have hper : Equiv (reg (fun c => AB c = true) ((25, 34, 18) + (k : ℤ) • (0, 1, 1)))
      (S (94161 + 28 * k)) (shift ((25, 34, 18) + (k : ℤ) • (0, 1, 1)) H0) := by
    clear hj
    induction k with
    | zero => simpa using facts.2.2.2.2.2
    | succ k ih =>
      have := period hdata ih
      rw [S_add] at this
      have e1 : ((25, 34, 18) : V) + (((k + 1 : ℕ) : ℤ)) • (0, 1, 1) =
          (25, 34, 18) + (k : ℤ) • (0, 1, 1) + (0, 1, 1) := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [e1, show 94161 + 28 * (k + 1) = 94161 + 28 * k + 28 by ring]; exact this
  obtain ⟨he, -⟩ := run3_equiv hper j (fun i hi => shift_traj hdata _ i (by omega))
  have ht := shift_traj hdata ((25, 34, 18) + (k : ℤ) • (0, 1, 1)) j hj
  rw [S_add] at he
  rw [he.1]
  simp only [reg, AB, decide_eq_true_eq] at ht
  have : ((run3 (shift ((25, 34, 18) + (k : ℤ) • (0, 1, 1)) H0) j).p -
      ((25, 34, 18) + (k : ℤ) • (0, 1, 1))).2.2 =
      (run3 (shift ((25, 34, 18) + (k : ℤ) • (0, 1, 1)) H0) j).p.2.2 - (18 + k) := by
    simp [Prod.smul_mk]
  rw [this] at ht
  linarith

/-- **A308563 is complete**: the ant is at the origin after `n` moves iff `n` is one of the
13 listed terms. -/
theorem a308563_complete (n : ℕ) : (S n).p = 0 ↔ n ∈ a308563 := by
  have r0 : Rep3 B3 (S 0) e0 := rep0
  have r1 : Rep3 B3 (S 7800) E1 := stepS (n := 0) (m := 7800) r0 chunk1
  have r2 : Rep3 B3 (S 15600) E2 := stepS (n := 7800) (m := 7800) r1 chunk2
  have r3 : Rep3 B3 (S 23400) E3 := stepS (n := 15600) (m := 7800) r2 chunk3
  have r4 : Rep3 B3 (S 31200) E4 := stepS (n := 23400) (m := 7800) r3 chunk4
  have r5 : Rep3 B3 (S 39000) E5 := stepS (n := 31200) (m := 7800) r4 chunk5
  have r6 : Rep3 B3 (S 46800) E6 := stepS (n := 39000) (m := 7800) r5 chunk6
  have r7 : Rep3 B3 (S 54600) E7 := stepS (n := 46800) (m := 7800) r6 chunk7
  have r8 : Rep3 B3 (S 62400) E8 := stepS (n := 54600) (m := 7800) r7 chunk8
  have r9 : Rep3 B3 (S 70200) E9 := stepS (n := 62400) (m := 7800) r8 chunk9
  have r10 : Rep3 B3 (S 78000) E10 := stepS (n := 70200) (m := 7800) r9 chunk10
  have r11 : Rep3 B3 (S 85800) E11 := stepS (n := 78000) (m := 7800) r10 chunk11
  have r12 : Rep3 B3 (S 93475) E12 := stepS (n := 85800) (m := 7675) r11 chunk12
  by_cases hbig : 94161 < n
  · obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 28 ∧ n = 94161 + 28 * k + j :=
      ⟨(n - 94161) / 28, (n - 94161) % 28, Nat.mod_lt _ (by omega), by omega⟩
    have hz := z_large k j hj
    have hn : 94161 + 28 * k + j ∉ a308563 := by simp [a308563]; omega
    simp only [hn, iff_false]
    intro h0; rw [h0] at hz; simp at hz; omega
  by_cases h13 : 93475 ≤ n
  · obtain ⟨a, ra, hok⟩ := scan3_spec 686 93475 scan_c13 r12 (n - 93475) (by omega)
    rw [S_add, show 93475 + (n - 93475) = n by omega] at ra
    rw [show 93475 + (n - 93475) = n by omega] at hok
    exact origin_iff ra hok
  rcases (show n ≤ 7800 ∨ (7800 ≤ n ∧ n ≤ 15600) ∨ (15600 ≤ n ∧ n ≤ 23400) ∨
      (23400 ≤ n ∧ n ≤ 31200) ∨ (31200 ≤ n ∧ n ≤ 39000) ∨ (39000 ≤ n ∧ n ≤ 46800) ∨
      (46800 ≤ n ∧ n ≤ 54600) ∨ (54600 ≤ n ∧ n ≤ 62400) ∨ (62400 ≤ n ∧ n ≤ 70200) ∨
      (70200 ≤ n ∧ n ≤ 78000) ∨ (78000 ≤ n ∧ n ≤ 85800) ∨ (85800 ≤ n ∧ n ≤ 93475) by omega)
    with h | h | h | h | h | h | h | h | h | h | h | h
  · -- chunk 1
    obtain ⟨a, ra, hok⟩ := scan3_spec 7800 0 scan_c1 r0 (n - 0) (by omega)
    rw [S_add, show 0 + (n - 0) = n by omega] at ra
    rw [show 0 + (n - 0) = n by omega] at hok
    exact origin_iff ra hok
  · -- chunk 2
    obtain ⟨a, ra, hok⟩ := scan3_spec 7800 7800 scan_c2 r1 (n - 7800) (by omega)
    rw [S_add, show 7800 + (n - 7800) = n by omega] at ra
    rw [show 7800 + (n - 7800) = n by omega] at hok
    exact origin_iff ra hok
  · -- chunk 3
    obtain ⟨a, ra, hok⟩ := scan3_spec 7800 15600 scan_c3 r2 (n - 15600) (by omega)
    rw [S_add, show 15600 + (n - 15600) = n by omega] at ra
    rw [show 15600 + (n - 15600) = n by omega] at hok
    exact origin_iff ra hok
  · -- chunk 4
    obtain ⟨a, ra, hok⟩ := scan3_spec 7800 23400 scan_c4 r3 (n - 23400) (by omega)
    rw [S_add, show 23400 + (n - 23400) = n by omega] at ra
    rw [show 23400 + (n - 23400) = n by omega] at hok
    exact origin_iff ra hok
  · -- chunk 5
    obtain ⟨a, ra, hok⟩ := scan3_spec 7800 31200 scan_c5 r4 (n - 31200) (by omega)
    rw [S_add, show 31200 + (n - 31200) = n by omega] at ra
    rw [show 31200 + (n - 31200) = n by omega] at hok
    exact origin_iff ra hok
  · -- chunk 6
    obtain ⟨a, ra, hok⟩ := scan3_spec 7800 39000 scan_c6 r5 (n - 39000) (by omega)
    rw [S_add, show 39000 + (n - 39000) = n by omega] at ra
    rw [show 39000 + (n - 39000) = n by omega] at hok
    exact origin_iff ra hok
  · -- chunk 7
    obtain ⟨a, ra, hok⟩ := scan3_spec 7800 46800 scan_c7 r6 (n - 46800) (by omega)
    rw [S_add, show 46800 + (n - 46800) = n by omega] at ra
    rw [show 46800 + (n - 46800) = n by omega] at hok
    exact origin_iff ra hok
  · -- chunk 8
    obtain ⟨a, ra, hok⟩ := scan3_spec 7800 54600 scan_c8 r7 (n - 54600) (by omega)
    rw [S_add, show 54600 + (n - 54600) = n by omega] at ra
    rw [show 54600 + (n - 54600) = n by omega] at hok
    exact origin_iff ra hok
  · -- chunk 9
    obtain ⟨a, ra, hok⟩ := scan3_spec 7800 62400 scan_c9 r8 (n - 62400) (by omega)
    rw [S_add, show 62400 + (n - 62400) = n by omega] at ra
    rw [show 62400 + (n - 62400) = n by omega] at hok
    exact origin_iff ra hok
  · -- chunk 10
    obtain ⟨a, ra, hok⟩ := scan3_spec 7800 70200 scan_c10 r9 (n - 70200) (by omega)
    rw [S_add, show 70200 + (n - 70200) = n by omega] at ra
    rw [show 70200 + (n - 70200) = n by omega] at hok
    exact origin_iff ra hok
  · -- chunk 11
    obtain ⟨a, ra, hok⟩ := scan3_spec 7800 78000 scan_c11 r10 (n - 78000) (by omega)
    rw [S_add, show 78000 + (n - 78000) = n by omega] at ra
    rw [show 78000 + (n - 78000) = n by omega] at hok
    exact origin_iff ra hok
  · -- chunk 12
    obtain ⟨a, ra, hok⟩ := scan3_spec 7675 85800 scan_c12 r11 (n - 85800) (by omega)
    rw [S_add, show 85800 + (n - 85800) = n by omega] at ra
    rw [show 85800 + (n - 85800) = n by omega] at hok
    exact origin_iff ra hok

/-- The page's comment: 49928 is the last term. -/
theorem a308563_last (n : ℕ) (h : (S n).p = 0) : n ≤ 49928 := by
  have := (a308563_complete n).mp h
  simp [a308563] at this; omega

end OeisA325953
