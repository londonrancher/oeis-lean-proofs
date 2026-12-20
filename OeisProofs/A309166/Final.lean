import OeisProofs.A309166.Main

/-!
# A309166: Blomberg's highway formula, with the sharp threshold

OEIS A309166, FORMULA (Lars Blomberg): "a(n+15) = a(n) + 9 for n > 2034." and "Recurrence:
a(n) = a(n-1) + a(n-15) - a(n-16) for n >= 2051."

* `a309166_formula`: `a(n+15) = a(n) + 9` for all `n > 2019`;
* `a309166_sharp`: it fails at `n = 2019` (`a(2019) = 235`, `a(2034) = 242`), so the sharp
  threshold is `n > 2019`; the page's `n > 2034` is true (`a309166_formula_page`) but not sharp.
  (Equivalently, `a(n) = a(n-15) + 9` holds exactly for `n > 2034`: the page's bound fits the
  formula written with `n - 15`.)
* `a309166_rec`: the recurrence holds for all `n ≥ 2036`; `a309166_rec_sharp`: it fails at
  `n = 2035` (page: `n ≥ 2051`, true but not sharp).
-/

namespace OeisA309166

open Tiling

theorem a_S (n : ℕ) : a309166 n = (S n).blk.card := rfl

theorem a309166_formula (n : ℕ) (hn : 2019 < n) : a309166 (n + 15) = a309166 n + 9 := by
  rw [a_S, a_S]; exact formula_core n (by omega)

/-- The page's statement. -/
theorem a309166_formula_page (n : ℕ) (hn : 2034 < n) : a309166 (n + 15) = a309166 n + 9 :=
  a309166_formula n (by omega)

theorem a309166_sharp : a309166 2019 = 235 ∧ a309166 2034 = 242 ∧
    a309166 (2019 + 15) ≠ a309166 2019 + 9 := by
  have h := sharp_core
  rw [show 2019 + 15 = 2034 from rfl] at h
  rw [show 2019 + 15 = 2034 from rfl, a_S, a_S]
  exact h

theorem at2020 : (go B1 tr 2020 e0).map FS.c = some 234 := by decide +kernel

theorem a2020 : a309166 2020 = 234 := by
  have h8 := at2020
  rcases h : go B1 tr 2020 e0 with _ | e
  · rw [h] at h8; simp at h8
  · rw [h] at h8
    simp only [Option.map_some, Option.some.injEq] at h8
    have r := go_rep 2020 rep0 h
    rw [a_S]; unfold S; rw [← r.2.2.2.2.2.2.1, h8]

theorem a309166_rec (n : ℕ) (hn : 2036 ≤ n) :
    (a309166 n : ℤ) = a309166 (n - 1) + a309166 (n - 15) - a309166 (n - 16) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
  have h1 := a309166_formula (m + 1) (by omega)
  have h2 := a309166_formula m (by omega)
  rw [show m + 1 + 15 = m + 16 by ring] at h1
  rw [show m + 16 - 1 = m + 15 by omega, show m + 16 - 15 = m + 1 by omega,
    show m + 16 - 16 = m by omega, h1, h2]
  push_cast; ring

theorem a309166_rec_sharp :
    (a309166 2035 : ℤ) ≠ a309166 2034 + a309166 2020 - a309166 2019 := by
  have h := a309166_formula 2020 (by omega)
  rw [show 2020 + 15 = 2035 from rfl] at h
  rw [h, a2020, a309166_sharp.1, a309166_sharp.2.1]
  norm_num

end OeisA309166
