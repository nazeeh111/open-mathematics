# Every admitted primitive filter of degree nine forces length-20 descent

For an odd prime field of order $p$ and a root $\lambda^2=-1$, consider filters $W$ with nonzero endpoints and finite pairs of sign rows satisfying $AW^*=\lambda BW$ in the ordinary polynomial ring. Normalize $W(0)=1$. Negating the second row exchanges the two roots. Primes congruent to three modulo four cannot supply such a root.

**Theorem.** At the least positive root of minus one in every odd prime field, exactly sixteen primitive degree-nine filters admit a positive word. All are over the field of five. For each of the eight admitted field-five quartics $U$ and each $\mu\in\{2,3\}$, one filter is
$$
W(z)=U(z^2)+\mu zU^*(z^2).
$$
The list has 16 distinct members. With $\lambda$ the target root, every word is uniquely the interleaving $A=E(z^2)+zF(z^2)$, $B=(\mu/\lambda)(E(z^2)-zF(z^2))$ of a word for $U$ at the root $\mu^{-1}$. Indeed $W^*=\mu W(-z)$ and coprimality give inclusion; the four length-ten blocks map bijectively to the four length-twenty blocks, and both languages are their concatenations. Each language consists of arbitrary concatenations of four signed binary blocks of length 20. Their two integer columns have Laurent Gram matrix $20I_2$, so complementary words are exactly the encodings of complementary outer sign pairs. In particular their lengths are exactly $20m$ for binary Golay lengths $m$. For an exponent dilation, split indices into residue classes, decode to a complementary sign array pair and project to a binary pair at $n/20$ as in the [companion paper](filter-descent.pdf).

Combining this result with the lower-degree classification proves that, at every odd prime divisor of a smallest outside-family length, both factor orientations have degree **at least ten** after reciprocal cancellation and removal of common exponent spacing. Larger effective degrees remain open.

| Degree-nine count | Value |
| --- | ---: |
| Sign prefixes | 131,072 |
| Distinct Gaussian lifts | 63,746 |
| Prefix and exceptional-prime pairs | 178,720 |
| Gaussian history states across lifts | 2,372,934 |
| Distinct odd split residual primes | 4,809 |
| Field candidates | 464,436 |
| Residue-vector states visited | 16,807,924 |
| Admitted filters including reciprocal inflations | 744 |
| Primitive admissions | 16 |

The largest stripped Gaussian residual norm was 10,169,933,765. The [full report](degree9-filters.results.json) lists every admitted filter, determinant histogram and candidate digest. The [language report](degree9-language-results.json) lists every shortest block and its Gram coefficients. For each filter, 312 to 586 reachable states suffice for exact product-automaton language equivalence. Every shortest block is itself a length-20 Golay word.

The 728 nonprimitive admissions can also be reconstructed: multiply every lower-degree primitive filter by every normalized reciprocal or anti-reciprocal factor of complementary degree. Dividing by the common factor with reversal recovers the primitive quotient, so the decomposition is unique. The contributions from field-five primitive degrees four through eight are 400, 240, 40, 24 and 16. Field-thirteen degree eight supplies eight more. The reconstruction agrees coefficient by coefficient with the unrestricted enumeration.

The [degree-nine runner](degree9_filters.py) uses the [all-prime first-residual argument](global_filters.md). Each of the 131,072 normalized sign prefixes has a unique lift over the Gaussian rationals. Any positive modular word can be repeated to reach the prefix width. For primes dividing the Gaussian determinant norm, the runner immediately solves the full affine prefix system in the prime field, including singular systems. For all other primes, a first failure of the lifted Gaussian recurrence, either in the word or in terminal zero padding, yields a nonzero Gaussian integer whose norm is divisible by the prime. A finite exploration of the exact histories and exact factorization of these norms therefore suffice. Identical rational lifts share their first-residual calculation. Distinct original prefixes still receive their own determinant-exception tests. The runner stores normalized candidates as fixed-width big-endian byte strings within each prime to limit memory.

For each candidate, cancel its greatest common divisor with its reversal as in the earlier proof, adjusting the sign of the root when necessary. Let the remaining primitive filter have degree $e$. The state after processing $j$ sign columns records the $e$ contributions to coefficients $j,\ldots,j+e-1$ already forced by those columns. A new column is allowed exactly when it cancels the first of these residues. Drop that residue and add the remaining contributions of the new column. At the end of a word, all remaining coefficients vanish exactly when the state is zero. Breadth-first search for a nonempty return to zero decides acceptance at arbitrary length and gives a shortest representative. Every accepted representative is checked by direct polynomial multiplication, both before and after restoring any common reciprocal factor.

The [fixed-prime cross-check](degree9_prime_control.py) solves every original prefix over each selected field directly, independently of the Gaussian first-residual and determinant candidate lists. Its automaton stores the last sign columns and tests forced zero padding; it does not use the pending-residue state. The [language check](degree9_languages.py) compares the full sign-history automaton at each admitted primitive filter with the trie for arbitrary concatenations of its shortest words. The [direct-field receipt](degree9-prime-control.json) records 60,130 candidates and 736 admissions at five, and 63,166 candidates and eight admissions at thirteen. The language check computes ordinary integer aperiodic correlations and all Laurent Gram coefficients. Every shortest word is independently identified in one of the two doubled length-ten seed families in Borwein and Ferguson, Theorem 1.2. All sixteen four-block dictionaries also agree with the explicit quartic interleaving construction.

Run from this directory with Python 3.10 or later. Each command uses one process.

~~~sh
python3 degree9_filters.py --degree 5 --output degree5-control.local.json
python3 degree9_filters.py --output degree9-filters.results.json
python3 degree9_languages.py
python3 degree9_prime_control.py --prime 5 13
~~~

The degree-five control requires exact agreement with the archived full candidate hash, the prime exceptions, the Gaussian state and residual statistics, and all admitted filters and shortest lengths. The all-prime enumeration and the treatment of arbitrary dilations use executable exact arithmetic and mathematical arguments outside Lean. For all sixteen listed filters at both roots, [Lean checks the original-row descent theorem](lean/degree-nine-verification.md), yielding a binary Golay pair of length $n/20$.
