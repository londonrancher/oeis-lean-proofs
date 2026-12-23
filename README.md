# oeis-lean-proofs: machine-checked results on OEIS sequences (Lean 4 + Mathlib)

Author: Michael Archuleta. Prepared with AI assistance (Anthropic's Claude). Every result listed as **proved** below compiles in Lean 4 with Mathlib, with no `sorry`, no `native_decide` and no added axioms: `#print axioms` (in each folder's `Axioms.lean`) shows only axioms among `propext`, `Classical.choice` and `Quot.sound`. Long finite computations are checked by Lean's kernel with `decide +kernel`.

**Fact versus inference.** "Proved" means the Lean statement compiles as described; you can check this yourself (see Building). Whether a result is *new* is our inference from searches of OEIS, GitHub and the web in December 2026; the sequence authors or others may hold earlier, unpublished results. Each Lean definition was checked against the DATA terms on the OEIS page, but whether a definition faithfully captures the page's wording is a judgement you should check too.

Licence: Apache License 2.0 (see `LICENSE`), the licence Mathlib uses.

## Building

Requires `elan`. The toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.34.1`) and Mathlib is pinned to tag `v4.34.1` (commit in `lake-manifest.json`).

    lake exe cache get        # download prebuilt Mathlib
    lake build                # builds every file listed in OeisProofs.lean (279 modules)

`AXIOMS.txt` lists the `#print axioms` output for every main theorem, from a clean build on 20 Dec 2026.

Memory and time. `lake build` runs several modules in parallel, and a few modules are large, so on a machine with less than about 32 GB build the heavy ones one at a time first:
- `OeisProofs/A325953/Chunks.lean` peaks at about 9.5 GB (`lake build OeisProofs.A325953.Chunks`).
- `OeisProofs/A308563/C1.lean` … `C12.lean` need about 5.5 GB each: `for k in 1 2 3 4 5 6 7 8 9 10 11 12; do lake build OeisProofs.A308563.C$k; done`.
- `OeisProofs/A399658/AlperComp.lean` takes about 6 minutes and several GB.
- `OeisProofs/Rows/G72.lean` and `G82.lean`, `OeisProofs/Squares/GS58.lean` and `PerS.lean`, `OeisProofs/A322290/Main.lean` and `OeisProofs/A309293/Main.lean` take 1–3 minutes each (up to about 5 GB).

To see the axiom lists, build any `OeisProofs/<folder>/Axioms.lean`.

## Results

Links go to the OEIS entries. Theorem names are in the namespace of each folder's files.

### A399658 (return times of a jumping walk; sequence and conjectures by Alper Ferudun, 2026), https://oeis.org/A399658
- `A399658/Log.lean`, `return_time_log_lower_bound`: if the walk returns at time T, then n(n+1) ≤ T + 2n(⌊log₂ n⌋ + 1). So a(n) ≥ n² − n − 2n·log₂ n and a(n)/n² → 1. The author proved n²/4 and conjectures a(n) ≥ n² − 5n (open in general; proved below when 2n + 1, 2n − 1 or 2n − 3 is a power of 3, 5, 11, 13 or a similar prime). *Appears new.*
- `A399658/Main.lean`, `return_time_quadratic_lower_bound` (a(n) ≥ (4n² + 8n)/7) and `A399658/Sqrt.lean`, `return_time_sqrt_lower_bound`: earlier, weaker bounds.
- `A399658/Local.lean`, `local_conjecture_false`: the author's per-site ("local") conjecture that a site keeps at most 3 unused exits is false; it fails at n = 2^63. *Appears new.*
- `A399658/Upper.lean`, `A399658/Exact.lean`: upper bounds and an exact layer formula. These make the author's own method explicit; not new.

Results of Alper Ferudun, the sequence's author (communicated by the author, Dec 2026). The statements and the paper proofs are his; ours are the Lean proofs.
- `A399658/Zeros.lean`, `zeros_of_good` and `return_time_log2_ferudun`: Ferudun's binary-zeros lemma (if the mirrored coordinate r is good, i.e. its exit is unused, at depth i, then r − 1 has at least i + 1 zeros in binary) and his bound a(n) ≥ n² − n·log₂ n + 1 for n ≥ 1. The same count gives `return_time_log2_sharp`: a(n) ≥ n² + n − n·log₂ n + 1/2 for n ≥ 2 (this sharpening, by n − 1/2, is ours).
- `A399658/AlperLocal.lean`, `exactly_four_unused`, `exactly_four_unused'`, `local_conjecture_false_small`: Ferudun's much smaller failure of the local conjecture. At n = 7949190205 the sites x = 2649730068 and x = −2649730067 each keep **exactly** four unused exits. (`AlperComp.lean` holds the kernel computation.) That it is exactly four, for both sites, is our addition.
- `A399658/SiteLog.lean`, `site_deficit_log_pred`: Ferudun's per-site bound: for n ≥ 2 no site keeps more than ⌊log₂(n−1)⌋ unused exits (sharper than `site_deficit_log` in `Log.lean`); `site_deficit_log_sharp`: a site with D ≥ 1 unused exits has D ≤ ⌊log₂(n−D)⌋.

Our further results (Michael Archuleta, Dec 2026).
- `A399658/Reduce.lean`, `deficit_eq` and `conj_iff`: an exact reformulation of the open conjecture a(n) ≥ n² − 5n as a statement about level counts (the good coordinates at levels ≥ 3 must be paid for by the bad ones at levels 0, 1, 2). `deficit_eq` is Ferudun's layer theorem, a(n) = Σᵢ |Bᵢ|, and `conj_iff` is the equivalent form he states, both in the revised proofs file on the OEIS page (https://oeis.org/A399658/a399658_2.txt); our Lean proofs were written independently. `conj_of_no_deep`, `conj_of_few_deep`: sufficient conditions.
- `A399658/Level1.lean`, `conj_of_level1`: the conjecture holds at n whenever #G₁·⌊log₂ n⌋ ≤ 4n, where G₁ is the set of coordinates good at level 1; `conj_of_cover`: an explicit orbit-covering criterion modulo 2n − 1 that implies it; `a_eq_of_pow_two_mod_pred`: if every residue modulo 2n − 1 is a power of 2, then exactly a(n) = n² − n + #B₀, where B₀ is the set of powers of 2 modulo 2n + 1 in [1, 2n]. *Appears new.* (By computation, not proof: the level-1 condition holds for about 97–99 % of tested n.)
- `A399658/Level1Coset.lean`, `conj_of_coset_hits`: level 1 as a coset-hitting problem. If for every divisor d ≤ G of 2n − 1 and every c coprime to (2n − 1)/d some t with 1 ≤ dt ≤ 2n − 2 has dt + 1 a power of 2 modulo 2n + 1 and t ∈ c·⟨2⟩ modulo (2n − 1)/d, and few residues share a factor larger than G with 2n − 1, then a(n) ≥ n² − 5n. `a_le_bad0`, `a_ge_bad0_sub`: n² − n + #B₀ − #G₁·⌊log₂ n⌋ ≤ a(n) ≤ n² − n + #B₀. `good1_card_ge`: a converse, #G₁ ≥ 2n − 2 − L·L′ whenever 2^L ≡ 1 modulo 2n + 1 and 2^L′ ≡ 1 modulo 2n − 1 (L, L′ > 0), so the level-1 test can pass only when the two orders of 2 multiply to about 2n or more (`order_product_of_level1`). Partial results, not the conjecture itself. *Appears new.*
- `A399658/ThreeFam.lean`, `conj_three_pow_family` and `conj_of_two_mul_sub_one_eq_three_pow`: Ferudun's conjectured bound a(n) ≥ n² − 5n holds for every n = (3^k + 1)/2, that is, whenever 2n − 1 is a power of 3. A partial result on one infinite family, not the conjecture itself. The conjecture is Ferudun's; the family proof and its formalization are ours. Proof: 2 is a primitive root modulo every power of 3, so modulo 2n − 1 the doubling orbit of a residue is its whole 3-adic valuation class, and the values 2^t − 1 with 2^t ≤ n cover every valuation class with 3^v ≤ log₂ n; the level-1 test `conj_of_level1` then passes. *Appears new.*
- `A399658/PrimePowFam.lean`, `conj_of_two_mul_sub_one_eq_prime_pow`, `conj_prime_pow_family`, `conj_small_prime_pows`: the same bound a(n) ≥ n² − 5n whenever 2n − 1 = p^k for an odd prime p such that 2 is a primitive root modulo p² (2 a primitive root mod p and p² ∤ 2^(p−1) − 1). Stated for every such p, and instantiated for the twelve below 100: 3, 5, 11, 13, 19, 29, 37, 53, 59, 61, 67, 83. This generalises `ThreeFam.lean` by the same argument. A partial result on infinitely many infinite families, not the conjecture itself; the conjecture is Ferudun's, the proof and formalization are ours. *Appears new.*
- `A399658/MoreFam.lean`, for the same primes p (odd, 2 a primitive root modulo p²): `a_eq_of_two_mul_add_one_eq_prime_pow`: if 2n + 1 = p^k then exactly a(n) = n² − n + (p − 1)·p^(k−1) (no coordinate is good at level 1; this is the equality case of Ferudun's upper bound a(n) ≤ n² − n + ord₂(2n+1)); `conj_of_level2`: a level-2 test, the conjecture holds at n whenever #G₂·⌊log₂ n⌋ ≤ 2n; `conj_of_two_mul_sub_three_eq_prime_pow`: the bound a(n) ≥ n² − 5n whenever 2n − 3 = p^k; `conj_small_prime_pow_families`: the bound whenever 2n + 1, 2n − 1 or 2n − 3 is a power of one of the twelve such primes below 100. Partial results on infinite families, not the conjecture itself; the conjecture is Ferudun's, these proofs and their formalization are ours. *Appears new.*
- `A399658/NearMiss.lean`, `near_miss`: at n = 7949190205, n(n+1) − a(n) ≥ 4.85·n.
- `A399658/FamNearMiss.lean`: near misses to the constant 5. `deficit_ge_599999_pow249`: at n = 2^249, n(n+1) − a(n) ≥ 5.99999·n, that is a(n) ≤ n² − 4.99999·n; `deficit_ge_59997_pow169` (≥ 5.9997·n at n = 2^169 + 1) and `deficit_ge_5997_pow107` (≥ 5.997·n at n = 2^107 + 1). So if a(n) ≥ n² − c·n holds for all n, then c ≥ 4.99999. This says nothing about the best constant for all sufficiently large n. *Appears new.*
- `A399658/Barrier.lean`, `order_bound_of_conj`: what any proof of the full conjecture must contain. If a(n) ≥ n² − 5n for every n, then for every e ≥ 2 and all L₀, L₃ > 0 with 2^L₀ ≡ 1 modulo 2^(e+1) + 3 and 2^L₃ ≡ 1 modulo 2^(e+1) − 3 (for instance the two orders of 2), 2^(e+1) + 2 ≤ L₀·(1 + 2(e+1)·(1 + (e+1)·(1 + L₃))) + 12. Roughly, 2k²·ord(2 mod 2^k + 3)·ord(2 mod 2^k − 3) ≥ 2^k: an exponential lower bound on a product of two orders of 2 in an explicit sparse family, which current number theory does not reach. Proof: apply `below_conjecture_of_small_orders` at n = 2^e + 1, where the orders modulo 2n − 1 and 2n − 3 are 2(e+1) and e+1. The conjecture is Ferudun's; this corollary and its formalization are ours. *Appears new.*
- `A399658/OrderQuadratic.lean`, `card_smallPairs_le`, `order_ge_quadratic`, `order_product_ge_quartic`: the best elementary bound we know for the orders in `Barrier.lean`. Modulo m = 2^k ± 3 the residue ∓3 is a power of 2, so every 2^a(∓3)^b is, and those with 2·2^a·3^b < m are distinct; hence ord(2 mod 2^k ± 3) ≥ ⌊(k+1)/2⌋·⌊(k+1)/4⌋ and the product of the two orders is at least the square of that. Quadratic in k, far below the exponential bound the barrier needs. A classical-style argument, not new mathematics.
- By computation, not in Lean: a(7949190205) = 63189624881571546124 (deficit 5.2390·n, so the conjecture holds there); for n ≤ 660,000 the largest (n(n+1) − a(n))/n is 4.3854, at n = 16384. The main conjecture a(n) ≥ n² − 5n remains **open** in general (proved only for the prime-power families in `ThreeFam.lean`, `PrimePowFam.lean` and `MoreFam.lean`).

### A401747 (reflecting companion walk, same author), https://oeis.org/A401747
- `A401747/Log.lean`, `return_time_log_lower_bound`: n(n+1)/2 ≤ T + (n−1)(⌊log₂(n−1)⌋ + 1), so a(n) ~ n²/2. The page has no lower bound. *Appears new.*
- `Fold_A399658_A401747/Compare.lean`, `a399658_le_two_mul_a401747`: A399658(n) ≤ 2·A401747(n) for every n; `Fold.lean` and `Converse.lean` show the two walks' sets of short sites correspond under a fold. Alper Ferudun also had this inequality, independently, in unposted notes of November 2026; ours is the Lean proof.

Results of Alper Ferudun on the two walks (communicated by the author, Dec 2026); the statements and paper proofs are his, the Lean proofs ours.
- `Fold_A399658_A401747/Equality.lean`, `a399658_eq_two_mul_a401747_iff`: for n ≥ 1, A399658(n) = 2·A401747(n) if and only if −1 is a power of 2 modulo 2n+1 (2n+1 in A014657, https://oeis.org/A014657).
- `Fold_A399658_A401747/Exact2.lean`, `used_iff_bad` and `a401747_exact`: the exact layer formula for A401747, a(n) = Σᵢ |S n i|. Ferudun's equality proof states this formula; the Lean proof of it (the converse "used ⇒ bad" for A401747) is ours.
- `Fold_A399658_A401747/Cell.lean`, `cell_deficit_eq_min`: an A401747 cell z has as many unused exits as the smaller of the A399658 sites z + 1 and −z; `cell_deficit_log_pred`: hence at most ⌊log₂(n−1)⌋ unused exits per cell for n ≥ 2 (one better than `A401747/Log.lean`).
- `Fold_A399658_A401747/Log401.lean`, `a401747_log2_ferudun`: A401747(n) ≥ n(n+1)/2 − (n/2)·log₂ n for n ≥ 1 (Ferudun's bound, Section 8 of his revised proofs file; statement and paper proof by the author, Lean proof ours). Via `deficit401_le_zeros` (n(n+1) ≤ 2·a(n) + 2·∑_{s<n} nz s) and `Zs_pow_bound` (2^(2·∑_{s<N} nz s) ≤ N^N).

### A401496 (labeled Riordan graphs whose complement is also Riordan; Mwafise 2026), https://oeis.org/A401496
- `A401496/Main.lean`, `A401496_a_odd`, `A401496_a_even`: the page's conjectured closed forms a(2k+1) = (3·8^k + 4)/7 and a(2k) = (10·8^(k-1) + 4)/7 hold for all k, stated for graphs on Fin n exactly as in the OEIS definition (A401493). *Appears new* (no pending OEIS draft on 23 Dec 2026).
- `A401496_rec`: the conjectured recurrence a(n) = 8·a(n-2) - 4 for n ≥ 3.
- `A401496_diff`, `A401496_sum`: the conjectured a(n+1) - a(n) = 2^floor(3(n-1)/2) and a(n) = 1 + Σ_{k=1..n-1} 2^floor(3(k-1)/2). (The g.f. and the A113836 form follow from these on paper; not formalized.)
- `char_good`: the structure behind it. With g(0) = 1 and f = t·b, the complement is Riordan iff b(0) = 1 and either t^(n-2) divides b - 1, or b - 1 has exact order m < n - 2 and 1/(1-t) + g has a nonzero coefficient below 2m + 4 - n.

### A402341 (central coefficients of (1 + x + … + x^15)^n; Hussain 2026), https://oeis.org/A402341
Credit: the page's conjecture, and the same law for every 2^m, were proved first by Wang Cheng Wei, who also has a Lean 4 proof (https://github.com/david0041887/OeisProofs, `OeisProofs/A402341/Basic.lean`; proposed on the OEIS page 17 Dec 2026). Ours was found independently on 23 Dec 2026, before we knew of that work, and is a second proof.
- `A402341/Main.lean`, `A402341_conjecture`: for even n, the 2-adic valuation of the central coefficient equals the binary digit sum of 15n/2. Not new.
- `padicVal_central`: the same law for (1 + x + … + x^(2^m − 1))^n, every m and every even n (digit sum of (2^m − 1)n/2). Not new.
- `padicVal_central_prod`: a more general form for ∏ (1 + x^(2^i))^(2rᵢ), i < m, with digit sum of ∑ rᵢ·2^i. Not stated in Wang's file.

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
- Credit: ckpxgfnksd-max [posted informal proofs](https://github.com/lefttosolve2/open-math-agents/pull/193808#issuecomment-7510773953) of the Hutchinson, Sloane, periodicity and zero-position conjectures and the A336190 formula on 8 Dec 2026. Squee451 [first proved](https://github.com/lefttosolve2/open-math-agents/pull/33992) y = A336033 in Lean. The Lean proofs of the other statements here *appear new*.

### A329981 (Sigrist 2019), https://oeis.org/A329981
- `A329981/Main.lean`, `zeroPos_second_diff_periodic`: the page's conjecture holds: the second differences of the zero positions are 6-periodic (0, 4, −4, 6, −2, 2) from the third zero on; `zeroPos_second_diff_not_periodic_two` shows that start is sharp; also a closed form and `infinitely_often`. *Appears new.*

### A337835 (Bernáth 2020), https://oeis.org/A337835
- `A337835/Main.lean`, `a_bounds_round`: −(round √n − 1) ≤ a(n) ≤ round √n, the sharp form of the page's empirical envelope, with an exact block formula. *Appears new as a proof.*

### A355080, https://oeis.org/A355080
- `A355080/Main.lean`, `nagy`: Nagy's observation on the page: between consecutive records, the value 1 appears exactly once. *Appears new.*

### A325953 (3D Langton's ant), https://oeis.org/A325953
- `A325953/Main.lean`, `a325953_formula`: Wang's formula a(n) = a(n−28) + 4 for n ≥ 93504, sharp (`a325953_sharp`); `a325953_diff_periodic`: first differences are 28-periodic from index 93476 (sharp, `a325953_diff_sharp`). The page's comment says "beginning at generation 93475", which is off by one. First formal proof, as far as we found.
- Shared ant definitions are in `Langton/`.

### Two ants, four tilings and the R-pentomino (hostile-reviewed, added 20 Dec 2026)
A search of GitHub, OEIS and the web in December 2026 found no earlier formal proof of these statements. Long transients are checked by Lean's kernel (`decide +kernel`) and highway lemmas cover all later steps.
- A326352 (two Langton's ants; Sigrist 2019), https://oeis.org/A326352: `a326352_formula` a(n+104) = a(n) + 24 for n ≥ 14373, sharp (`a326352_sharp`); the two highways never interact (shared code `Langton/Two.lean`).
- A308973 (ant on the truncated square tiling 4.8.8), https://oeis.org/A308973: `a308973_formula` a(n+12) = a(n) + 6 for n ≥ 34, sharp (`a308973_sharp`).
- A325631 (elongated triangular tiling), https://oeis.org/A325631: `a325631_formula` a(n) = a(n−51) + 11 for n ≥ 1159, sharp (`a325631_sharp`). The page has no program; our tiling model reproduces DATA.
- A322567 (2-uniform tiling 3.12.12; 3.4.3.12), https://oeis.org/A322567: `a322567_formula` a(n+39) = a(n) + 13 for n > 66285, sharp (`a322567_sharp`); also the page's seven stated onsets 3328, 25256, 66285, 177723, 255119, 354465 and 415327, one representative start each (`onset_formula_*`, `onset_sharp_*`). The page does not say which start gives which onset; the matching is ours.
- A309064 (snub square tiling), https://oeis.org/A309064: `a309064_formula` a(n+1025) = a(n) + 25 for n > 96420, sharp (`a309064_sharp`).
- A268857 (R-pentomino in the Game of Life), https://oeis.org/A268857: the population is 116 at every generation from 1103 on, and 1103 is sharp (`a268857_stable`, `a268857_sharp`, `a268857_stable_iff`); all 72 DATA terms (`a268857_values`). Shared code `Life/Fast.lean`.

### Langton's ant on other grids and tilings (14 sequences)
Shared code: `Langton/` (square-grid and 3D ants), `Tiling/` (table-driven ants on periodic tilings; `Tiling/Cycle.lean` turns one fast run into a periodicity proof), `A255938/` (the classic ant facing west and its highway, used by A274370; the A255938/A274369 formulas there are reused, not listed as results of this batch). For the three tilings with no program on the page (A322290, A309241, A309293) the tiling is our own geometric construction, pinned by agreement with the whole b-file or DATA. A search of GitHub, OEIS and the web in December 2026 found no earlier formal proof of any of these statements.
- A322290 (ant on the 2-uniform tiling 4.6.12; 3.4.6.4), https://oeis.org/A322290: `a322290_periodic` a(n+276) = a(n), with 276 the least period (`a322290_least_period`); all 277 b-file terms; the comment on other starts in full: the 60 legal starts have cycle lengths exactly 68, 96, 276, 1320 and 2092 (`starts_complete`, `starts_lengths`, `a322290_all_starts`).
- A309241 (rhombitrihexagonal tiling 3.4.6.4), https://oeis.org/A309241: a(n+448) = a(n) with least period 448; maximum 33, first at n = 185 (`a309241_periodic`, `a309241_least_period`, `a309241_max`).
- A309293 (snub trihexagonal tiling), https://oeis.org/A309293: the whole state returns after 28292 steps and not before; the maximum is 174, at n = 8148 (`a309293_return`, `a309293_minimal`, `a309293_max`).
- A309166 (truncated hexagonal tiling 3.12.12), https://oeis.org/A309166: `a309166_formula` a(n+15) = a(n) + 9 for n > 2019, and it fails at n = 2019 (`a309166_sharp`). The page's bound n > 2034 is true but not sharp (`a309166_formula_page`). The page's recurrence holds from n ≥ 2036, not only from 2051, and fails at 2035 (`a309166_rec`, `a309166_rec_sharp`).
- A326693, A326694, A326695 (three-colour ant), https://oeis.org/A326693, https://oeis.org/A326694, https://oeis.org/A326695: all three are periodic with period 276, and the whole configuration has least period 276 (`a326693_periodic`, `a326694_periodic`, `a326695_periodic`, `config_period`).
- A274370 (classic ant, y-coordinate), https://oeis.org/A274370: `a274370_formula` a(n+104) = a(n) − 2 for n > 9974, failing at n = 9974 (`a274370_sharp`). The page's bound n > 9975 is true but not sharp (`a274370_formula_page`).
- A261990 (colour read by the classic ant), https://oeis.org/A261990: periodic with period 104 from n = 9977, and not from 9976 (`a261990_periodic`, `a261990_sharp`).
- A102358 (times at which the classic ant is at the origin), https://oeis.org/A102358: the 29 listed times are exactly all of them (`a102358_complete`).
- A102369 (intervals between those arrivals), https://oeis.org/A102369: `a102369_complete` gives the complete list of intervals between successive arrivals; there are no further arrivals.
- A325954, A325955 (blue and yellow cells of the 3D ant), https://oeis.org/A325954, https://oeis.org/A325955: a(n) = a(n−28) + 2, respectively + 4, for n ≥ 93504, and both fail at n = 93503 (`a325954_formula`, `a325954_sharp`, `a325955_formula`, `a325955_sharp`).
- A308563 (times at which the 3D ant is at the origin), https://oeis.org/A308563: the 13 listed times are exactly all of them; the last is 49928 (`a308563_complete`, `a308563_last`).

### Conway's Game of Life (15 sequences)
Shared code: `Life/` (B3/S23 on ℤ², periodicity, still lifes and oscillators plus escaping gliders), `Rows/` (rows of n cells), `Squares/` (n × n squares and checkerboards), `Torus8/` (the 8 × 8 torus). Each Lean data list was compared with the page DATA. A search of GitHub, OEIS and the web in December 2026 found no earlier formal proof of these statements, except that the pentadecathlon's period has been formalized elsewhere.
- A268575 (Die hard), https://oeis.org/A268575: all 131 terms, and the population is empty exactly from generation 130 on (`a268575_values`, `run_empty_iff`).
- A179415, https://oeis.org/A179415: all 70 terms; from generation 65 on the pattern is a still life of 16 cells, and 65 is sharp (`a179415_stable_iff`).
- A268284 (pentadecathlon), https://oeis.org/A268284: the population follows the listed period-15 pattern for every n, with exact period 15 (`a268284_life`, `penta_period`, `penta_least_period`). Not new.
- A099733 (final populations of n × n squares), https://oeis.org/A099733: all 28 terms, with exact pre-periods and the comment's classification (`a099733_final`, `static*`, `loop*`, `empty*`), and the comment on n = 29. **Page issue:** the comment lists n = 27 among the squares that reach a static state; in fact the 27 × 27 square ends in an exact period-2 loop with constant population 312 and never becomes static (`loop27`, `not_static27`).
- A061342 (period of the stationary component for a row of n cells), https://oeis.org/A061342: all 87 terms, including the 9 rows that emit gliders, and the period is well defined (`a061342_exact`, `statPer_unique`, `a061342_gliders`).
- A152389 (steps for a row of n cells to stabilize), https://oeis.org/A152389: all 63 terms: 62 exactly (`a152389_periodic`), and for n = 56 that the row has stabilized at step 246 (`a152389_56`) and at no earlier step (`Life.Rows.A56.a152389_56_least`, in `A152389/Least56.lean`; the moving parts are taken to be period-4 spaceships, as the gliders here are).
- A110910 (number of configurations of a row of n cells, 0 = infinitely many), https://oeis.org/A110910: all 66 terms, including a(56) = 0 (`a110910_ncard`, `a110910_56_infinite`).
- A089520 (steps for an n × n square to die out or cycle, −1 if never), https://oeis.org/A089520: all 63 terms, including −1 at n = 58 and 59, where 8 gliders escape (`a089520_spec`, `a089520_58`, `a089520_59`).
- A352285 (the same for n × n checkerboards), https://oeis.org/A352285: all 63 terms, including −1 at n = 47, 55 and 59 (`a352285_spec`, `a352285_47`, `a352285_55`, `a352285_59`).
- A179409, A179410, A179411 (alive cells, columns and rows on the 8 × 8 torus), https://oeis.org/A179409, https://oeis.org/A179410, https://oeis.org/A179411: all DATA terms; the pattern has exact period 48 and its second half mirrors the first (`periodP9`, `leastP9`, `mirrorP9`); each sequence has least period 24 and the stated mean (`a_period`, `a_least`, `a_sum`); for A179409 also the lexicographic-rotation comment and that all terms are even (`a_lex`, `a_even`).
- A179412, A179413, A179414 (the same for the second torus pattern), https://oeis.org/A179412, https://oeis.org/A179413, https://oeis.org/A179414: all DATA terms; exact period 132 with mirror symmetry (`periodP12`, `leastP12`, `mirrorP12`); least period 66, the stated means, the lexicographic-rotation comments, and A179412's set of values (`a_range`).

## What is not here
Further Lean work on other sequences exists but is held back until it has been independently reviewed.
