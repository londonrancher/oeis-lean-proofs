import OeisProofs.A325953.Main

/-!
# A308563: a time-aware scan of the 3D fast model (origin visits)
-/

namespace OeisA325953

open Langton3

/-- Check `ok k e` at times `k, …, k + n` along the fast run. -/
def scan3 (ok : ℕ → FS3 → Bool) : ℕ → ℕ → FS3 → Bool
  | 0, k, e => ok k e
  | n + 1, k, e => ok k e &&
    match fstep3 B3 e with
    | some e' => scan3 ok n (k + 1) e'
    | none => false

theorem scan3_spec {ok : ℕ → FS3 → Bool} : ∀ n k {s : Ant3} {e : FS3},
    scan3 ok n k e = true → Rep3 B3 s e →
    ∀ j ≤ n, ∃ a, Rep3 B3 (run3 s j) a ∧ ok (k + j) a = true := by
  intro n
  induction n with
  | zero =>
    intro k s e hg h j hj
    obtain rfl : j = 0 := by omega
    exact ⟨e, h, hg⟩
  | succ n ih =>
    intro k s e hg h j hj
    simp only [scan3, Bool.and_eq_true] at hg
    obtain ⟨hok, hg⟩ := hg
    rcases j with _ | j
    · exact ⟨e, h, hok⟩
    rcases hs : fstep3 B3 e with _ | e'
    · rw [hs] at hg; exact absurd hg (by simp)
    rw [hs] at hg
    rw [run3_succ']
    obtain ⟨a, ha, hk⟩ := ih (k + 1) hg (fstep3_rep h hs) j (by omega)
    exact ⟨a, ha, by rw [show k + (j + 1) = k + 1 + j by ring]; exact hk⟩

/-- **A308563**: the 13 terms. -/
def a308563 : List ℕ := [0, 4, 8, 18, 130, 2206, 4326, 4650, 16344, 16814, 47942, 48000, 49928]

/-- The test: "the ant is at the origin iff the time is a listed term". -/
def okO (k : ℕ) (a : FS3) : Bool := (a.x == 22 && a.y == 17 && a.z == 23) == a308563.contains k

end OeisA325953
