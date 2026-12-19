# oeis-lean-proofs: machine-checked results on OEIS sequences (Lean 4 + Mathlib)

Author: Michael Archuleta. Prepared with AI assistance (Anthropic's Claude). Every result listed as **proved** below compiles in Lean 4 with Mathlib, with no `sorry`, no `native_decide` and no added axioms: `#print axioms` (in each folder's `Axioms.lean`) shows only axioms among `propext`, `Classical.choice` and `Quot.sound`. Long finite computations are checked by Lean's kernel with `decide +kernel`.

**Fact versus inference.** "Proved" means the Lean statement compiles as described; you can check this yourself (see Building). Whether a result is *new* is our inference from searches of OEIS, GitHub and the web in December 2026; the sequence authors or others may hold earlier, unpublished results. Each Lean definition was checked against the DATA terms on the OEIS page, but whether a definition faithfully captures the page's wording is a judgement you should check too.

Licence: Apache License 2.0 (see `LICENSE`), the licence Mathlib uses.

## Building

Requires `elan`. The toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.34.1`) and Mathlib is pinned to tag `v4.34.1` (commit in `lake-manifest.json`).

    lake exe cache get        # download prebuilt Mathlib
    lake build                # builds every file listed in OeisProofs.lean

`AXIOMS.txt` lists the `#print axioms` output for every main theorem, from a clean build on 19 Dec 2026.

Memory: `OeisProofs/A325953/Chunks.lean` peaks at about 9.5 GB; build it alone (`lake build OeisProofs.A325953.Axioms`) on smaller machines. To see the axiom lists, build any `OeisProofs/<folder>/Axioms.lean`.

## Results

Links go to the OEIS entries. Theorem names are in the namespace of each folder's files.

### A399658 (return times of a jumping walk; sequence and conjectures by Alper Ferudun, 2026), https://oeis.org/A399658
- `A399658/Log.lean`, `return_time_log_lower_bound`: if the walk returns at time T, then n(n+1) ≤ T + 2n(⌊log₂ n⌋ + 1). So a(n) ≥ n² − n − 2n·log₂ n and a(n)/n² → 1. The author proved n²/4 and conjectures a(n) ≥ n² − 5n (still open). *Appears new.*
- `A399658/Main.lean`, `return_time_quadratic_lower_bound` (a(n) ≥ (4n² + 8n)/7) and `A399658/Sqrt.lean`, `return_time_sqrt_lower_bound`: earlier, weaker bounds.
- `A399658/Local.lean`, `local_conjecture_false`: the author's per-site ("local") conjecture that a site keeps at most 3 unused exits is false; it fails at n = 2^63. *Appears new.*
- `A399658/Upper.lean`, `A399658/Exact.lean`: upper bounds and an exact layer formula. These make the author's own method explicit; not new.

### A401747 (reflecting companion walk, same author), https://oeis.org/A401747
- `A401747/Log.lean`, `return_time_log_lower_bound`: n(n+1)/2 ≤ T + (n−1)(⌊log₂(n−1)⌋ + 1), so a(n) ~ n²/2. The page has no lower bound. *Appears new.*
- `Fold_A399658_A401747/Compare.lean`, `a399658_le_two_mul_a401747`: A399658(n) ≤ 2·A401747(n) for every n; `Fold.lean` and `Converse.lean` show the two walks' sets of short sites correspond under a fold. The sequences' author, Alper Ferudun, tells us he had this inequality in unposted notes from November 2026; this is its first public statement and machine check.

### A358338 (Vovard 2022), https://oeis.org/A358338
- `A358338_Envelope/Main.lean`, `not_ceil_sqrt_bound`: the page's empirical bound a(n) ≤ ⌈√(2n)⌉ is **false**; Lean shows a(n) = 10924 for some n ≤ 59,655,813, where ⌈√(2n)⌉ ≤ 10923. (The first failure, n = 59,654,363, was found by computation and is not itself the Lean statement.) *Appears new.*
- `A358338_Observations/`: the page's other observations are theorems: every value occurs, new records grow by 1, and the first occurrence of x > 3 comes right after a 1 and is followed by x − 1 (`a_surj`, `a_first_occurrence`, `first_preceded_by_one`, `first_followed`).
- `A358338_Growth/`: every a(n) ≤ √(2n) + 2·log₂ n + 3, and some a(i), i ≤ n, is ≥ √(2n) − 3 (`a_upper`, `a_max_lower`).
- `A358338_ConstantBound/`: a(n) ≤ √(2n) + C for a constant C holds if and only if an explicit sum F(D) about powers of 2 modulo odd numbers is O(D) (`a_upper_of_F`, `F_le_of_a_upper`). Whether F(D) = O(D) is open.
- `A358338_Count/`: the number of times x occurs among a(1..k) is √(2k) − x within log₂ k + 5 (`count_lower`, `count_upper`). This corrects the page's observation "√(2k) − x − 1" slightly: the true offset is about +½ for small x and −½ for large x.

### A340488 family (A340488, https://oeis.org/A340488; A336190, https://oeis.org/A336190; A336033, https://oeis.org/A336033; A340500, https://oeis.org/A340500)
- `A340488/Main.lean`, `hutchinson` and `hutchinson_sharp`: Hutchinson's conjecture on the page (each v < 2^h appears at least (3/4)·2^h times among the first 4^h terms), sharp, with exact counts.
- `A340488/Main.lean`, `sloane_le` and `sloane_first`: Sloane's conjecture on the page, both parts.
- `A340488_Sigrist/Main.lean`, `sigrist_general`: Sigrist's periodicity conjecture for every k, with the periods he listed (`sigrist_k2` … `sigrist_k6`).
- `A336190/Main.lean`, `zeros_eq_A336190`: the zeros of A340488 sit exactly at A336190; also the conjectured formula on the A336190 page (`A336190_formula`) and the recurrence on the A336033 page (`A336033_fractal`).
- `A340500/Main.lean`, `sigrist_A340500`: Sigrist's conjecture that every term of A340488 fits inside the bits of its running maximum.
- Credit: the public "Left to Solve" effort (https://github.com/lefttosolve2/open-math-agents) proved a different conjecture on A340488 and the identity y = A336033 used here, and remarked the A336190 formula informally. The other statements here *appear new* as proofs.

### A329981 (Sigrist 2019), https://oeis.org/A329981
- `A329981/Main.lean`, `zeroPos_second_diff_periodic`: the page's conjecture holds: the second differences of the zero positions are 6-periodic (0, 4, −4, 6, −2, 2) from the third zero on; `zeroPos_second_diff_not_periodic_two` shows that start is sharp; also a closed form and `infinitely_often`. *Appears new.*

### A337835 (Bernáth 2020), https://oeis.org/A337835
- `A337835/Main.lean`, `a_bounds_round`: −(round √n − 1) ≤ a(n) ≤ round √n, the sharp form of the page's empirical envelope, with an exact block formula. *Appears new as a proof.*

### A355080, https://oeis.org/A355080
- `A355080/Main.lean`, `nagy`: Nagy's observation on the page: between consecutive records, the value 1 appears exactly once. *Appears new.*

### A325953 (3D Langton's ant), https://oeis.org/A325953
- `A325953/Main.lean`, `a325953_formula`: Wang's formula a(n) = a(n−28) + 4 for n ≥ 93504, sharp (`a325953_sharp`); `a325953_diff_periodic`: first differences are 28-periodic from index 93476 (sharp, `a325953_diff_sharp`). The page's comment says "beginning at generation 93475", which is off by one. First formal proof, as far as we found.
- Shared ant definitions are in `Langton/`.

## What is not here
Further Lean work on Langton's-ant variants, ants on other tilings and Game of Life patterns exists but is held back until it has been independently reviewed.
