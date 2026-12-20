# 10 · Binary aperiodic Golay lengths

**There is no binary aperiodic Golay pair at 164, 212 or 244.** The first undecided candidate is 170. The unrestricted length conjecture remains open.

[Length-164 paper](length164/golay164.pdf) · [LaTeX](length164/golay164.tex) · [arXiv package](length164/golay164-arxiv.zip) · [Certificates and Lean scope](length164/reproduction.md) · [Earlier exclusions at 106, 116, 122, 130, 136, 146 and 148](paper.pdf) · [Portfolio entry](https://nazeeh111.github.io/research/golay-lengths/)

## Finite descent and the three-exception classification

[Consolidated preprint](descent/descent.pdf) · [LaTeX](descent/descent.tex) · [Source package](descent/descent-arxiv.zip) · [Exact tests, internal review and Lean scope](descent/) · [Source and replay record](status-2026-12-20.md)

Call a normalized rotation parameter **exceptional** if it lies outside $0,\pm1$. For exactly $e$ exceptions with $0\le e\le3$, all denominators are powers of two and the lengths are precisely $2^j10^e$ for nonnegative $j$. The paper proves the case $e=3$ using reflection at an odd prime and the matching at two.

For any $e>0$, a length greater than $2^{10e-4}$ gives two smaller binary Golay lengths whose product is the original length. The same signed exceptional list occurs in order at a length of the same odd part at most $2^{(10e-4)^2}$. For a fixed odd part and a fixed count of parameters with an odd prime in the denominator, this makes existence across all powers of two decidable.

There is no general upper bound here on that count. At 170 it must be at least six. The investigation is **paused** with those cases still open. The formal results cover one change of place value and the numerical inequalities. The manuscript gives the structural proofs.

## Odd factors in rotation denominators

The first step established a lower bound of **four** normalized rational rotation parameters with an odd prime in their reduced denominators for every length $85\cdot2^a$. The current lower bounds are [five for the entire family](fourpoles/) and [six at 170](poles170/). This counts positions. Repeated primes are allowed. A local obstruction at two poles of the same prime and a bound on the coefficients of repeated products exclude all 19 lists for exactly three such positions. The exponent $a$ and the delays are unrestricted.

[Paper](threepoles/threepoles.pdf) · [LaTeX](threepoles/threepoles.tex) · [arXiv source](threepoles/threepoles-arxiv.zip) · [Exact checks and formal scope](threepoles/) · [Source and replay check](status-2026-12-20.md) · [Direct binary verification of the sign tables at 82 and 164](length164/direct_signs.py)

The [infinite-family extension](fourpoles/fourpoles.pdf) excludes the case of exactly four nondyadic positions at **every** length $85\cdot2^a$. Thus the uniform bound is now **five**. Reflections constrain the internal delays. Cutting at the remaining gaps leaves integral factors. Every possible factor containing an exceptional rotation has weight five or ten, so their product cannot have the required factor seventeen.

[LaTeX](fourpoles/fourpoles.tex) · [arXiv source](fourpoles/fourpoles-arxiv.zip) · [Records, independent checks and Lean scope](fourpoles/)

At **170** the [six-position bound](poles170/poles170.pdf) excludes four and five as well. The two remaining products, each with factors of weights five and seventeen, fail a necessary count of their support positions modulo seventeen. For any fixed odd part and number of nondyadic positions, the exceptional magnitudes come from a finite list independent of the power of two.

[LaTeX](poles170/poles170.tex) · [arXiv source](poles170/poles170-arxiv.zip) · [Lists, independent replays and Lean scope](poles170/) · [Fresh check of every high-multiplicity interval at 164](length164/compare_high.py)

## Four times a prime

At lengths **212 and 244**, three complete traversals give the same 666 and 42,144 ordered mask pairs, respectively, after normalization, ordering and regular descent. In each table one pair of masks survives sign parity. A single proof for the whole family forces a nonzero ordinary lag. The regular cases descend to lengths 106 and 122. At each of 212 and 244 exactly 512 ordered sign pairs have all positive-lag sums divisible by 64, and none attain 128.

At **164**, after imposing divisibility by 32, fifteen fixed lags suffice to rule out divisibility by 64. This is the minimum number of individual lag tests. The analogous minimum at 82, from modulus 16 to 32, is ten. Lean checks both lower bounds from actual sign rows. The upper bounds use the exhaustive mask tables.

[Paper](fourprime/fourprime.pdf) · [LaTeX](fourprime/fourprime.tex) · [arXiv package](fourprime/fourprime-arxiv.zip) · [Reproduction and Lean scope](fourprime/) · [All records](fourprime/certified/) · [Status and credit](status-2026-12-14.md)

## Complementary divisors and length 170

Write $C=(X+Y)/2$, $E=(X-Y)/2$. At length $2de$, reversing one original row exchanges the congruences $d\mid CQ-EP$ and $e\mid C'Q'-E'P'$ by an isometry using the corresponding scaled inner products. The result allows even divisors. For the least length outside the classical family, both factor norms in a nontrivial integral factorization of the disjoint split must be at least twenty.

At **170** every nonzero integral Laurent solution would have coefficient energy at least **15 at modulus 5** and **51 at modulus 17**. The search uses no span cutoff. The five surviving pairs of masks in the small-energy search all fail the sign equations. Larger energies remain possible.

[Paper](energy170/energy170.pdf) · [LaTeX](energy170/energy170.tex) · [arXiv source](energy170/energy170-arxiv.zip) · [Replay and formal scope](energy170/) · [Lean sign exclusions](energy170/Terminal.lean)

## Support separation and even denominators

At length **170** the two ternary supports must have at least seven unmatched sites under every relative shift and reflection. When the starts coincide, the symmetric difference must disagree with its reversal in at least six positions. At least three of the normalized rational rotation parameters must have even denominator. At every odd half-length greater than five at least two must. An infinite family passes the support equations but admits no signs by a calculation with eight ordinary lags.

[Paper](reflection/reflection.pdf) · [LaTeX](reflection/reflection.tex) · [arXiv source](reflection/reflection-arxiv.zip) · [Records and replay](reflection/) · [Lean sign obstruction](reflection/Reflection.lean) · [Prior work](status-2026-12-19.md)

## Displaced supports at every length

Split the binary rows twice into ternary rows. Allow either support to be reflected and translate them separately. If the initial positions are different and the supports differ at exactly three sites, the original length is ten. If the supports differ at zero or two sites with any initial positions, the length can be halved. The proof uses an explicit periodic word and has no search bound.

[Paper](mismatch/mismatch.pdf) · [LaTeX](mismatch/mismatch.tex) · [arXiv source](mismatch/mismatch-arxiv.zip) · [Verification](mismatch/) · [Lean lemmas](mismatch/Gap.lean) · [Prior work](status-2026-12-19.md)

## Integral factors and scalar division at 170

No product of integral complementary pairs of weights at most nineteen or equal to 34 gives binary output at length 170 after division by any power of two. The factors may have arbitrary spans. The same restriction holds for boxes of volume 170. Two searches over 2,374,634,546 assignments give the same two pairs of supports. Both violate the one-site theorem. Larger factors remain possible.

[Paper](normalization/normalization.pdf) · [LaTeX](normalization/normalization.tex) · [arXiv source](normalization/normalization-arxiv.zip) · [Programs and records](normalization/) · [Lean identities](normalization/Transport.lean) · [Source check](status-2026-12-19.md)

## Dyadic rotation parameters

If every parameter in the unique rational rotation list has a power-of-two denominator, the list consists of the stated blocks of sizes two and ten. The resulting lengths are exactly $2^a10^b$, without a bound on the number of exceptional stages. For any pair the least scalar denominator in a construction by constant integral rotations and signed shifts is the product of the reduced denominators. At length twenty, 1,024 of the 1,088 ordered pairs are dyadic.

[Paper](dyadicfilters/dyadicfilters.pdf) · [LaTeX](dyadicfilters/dyadicfilters.tex) · [arXiv source](dyadicfilters/dyadicfilters-arxiv.zip) · [Separate checks](dyadicfilters/) · [Lean prime restriction from ordinary lag sums](dyadicfilters/DyadicLength.lean)

## Spacing of the determinant congruence

At **170**, write $C=(X+Y)/2$ and $E=(X-Y)/2$ for the disjoint rows. If $E/C$ is a monomial times a rational function of $z^h$, then $h=1$ over the field of 17 elements and $h\le4$ over the field of five elements. At every length $2m>4$, spacing above one in the full congruence modulo $m$ gives descent by two or four, or the exceptional length ten. The argument does not force a nontrivial spacing.

[Paper](spacing/spacing.pdf) · [LaTeX](spacing/spacing.tex) · [arXiv source](spacing/spacing-arxiv.zip) · [Records and replay](spacing/) · [Lean reduction at 170](spacing/Length170.lean) · [Lean binary test](spacing/Powers.lean)

## Products with binary output on a box

For an arbitrarily long product of primitive ternary factors of weights at most 19, binary output on a box forces digits of sizes 2, 10, 20 and 26, each on one axis. Every side has classical length. Two ternary complementary rows whose supports differ at just one site have total weight one or five. Even after dividing an entire product of the small factors once by two, volume **170** is impossible. A hypothetical unrestricted pair need not have such a factorization.

[Paper](chains/chains.pdf) · [LaTeX](chains/chains.tex) · [arXiv source](chains/chains-arxiv.zip) · [Replay](chains/) · [Lean one-site theorem](chains/OneSite.lean) · [Lean projection lemmas](chains/Box.lean)

## Affine symmetries of antipodal products

At length **170** compare each row’s products at opposite positions, $X_i X_{i+85}$, with their reversal. The two rows give the same disagreement mask. Its only affine symmetries after centering are the identity and negation. The three multiplier checks cover 349,226,258 distinct unordered systems. For every odd half-length greater than one, the mask has no proper period of size at most 25. The uniform test uses 45,965,556 systems in 84 groups.

[Paper](affine170/affine170.pdf) · [LaTeX](affine170/affine170.tex) · [arXiv source](affine170/affine170-arxiv.zip) · [Records and replay](affine170/) · [Lean reduction](affine170/Selectors.lean) · [Source check](status-2026-12-17.md)

## Integral complementary pairs and three residue classes

For integral complementary pairs of norms **13 and 17**, all common nonzero roots of a row and its reciprocal lie on the unit circle. At norm 17 an explicit integral family has unbounded reduced span. The family uses coefficients of magnitude two.

For a binary pair of length $26d$ or $34d$ with $d>1$ odd, a determinant direction modulo $d$ at spacing at least five forces at least four classes in the shifted ternary split. At **170** and $d=5$, this leaves four or five classes. Lean proves the extraction of a square factor in the descent. The classification is computational.

[Paper](triple/triple.pdf) · [LaTeX](triple/triple.tex) · [arXiv source](triple/triple-arxiv.zip) · [Records and replay](triple/) · [Lean extraction](triple/Square.lean) · [Source check](status-2026-12-17.md)

## Standard periods of rank-two Hermitian forms

At every divisor of the half-length, the congruence on the disjoint rows has reduced minimum one at periods **1 through 5**, for either sign. In the larger class of rank-two positive definite unimodular Laurent forms, the first failure can be any period from 6 on. The finite sets of standard periods are exactly the sets containing 1 through 5 closed under all divisors for the cyclic sign, or under division by odd factors for the negacyclic sign. The realizations concern Hermitian forms. Existence of the sign rows at 170 remains open.

[Paper](smallperiods/smallperiods.pdf) · [LaTeX](smallperiods/smallperiods.tex) · [arXiv source](smallperiods/smallperiods-arxiv.zip) · [Tests and formal scope](smallperiods/) · [Lean bound](smallperiods/Seed.lean) · [Source check](status-2026-12-17.md)

## Signed reductions of the disjoint rows

At **170**, reducing the determinant module modulo either $z^k-1$ or $z^k+1$ gives minimum mass at least two for every $k\ge151$ at both divisors 5 and 17. Consequently an integral solution of energy 15 or 51, respectively, has zero combined autocorrelation at every lag greater than 150. This bounds the nonzero lags, allowing the span to be larger.

Two searches in each finite range agree on 752 groups. After accounting for four repeated masks across the ranges, 310 masks are nonunits and 857 fail the ordinary polynomial identity. The long-period equivalence applies at every even length.

[Paper](periods/periods.pdf) · [LaTeX](periods/periods.tex) · [arXiv source](periods/periods-arxiv.zip) · [Records, checks and proof scope](periods/) · [Lean factor identities](periods/SignedFactor.lean)

## Prefix determinants and reciprocal filters

A primitive reciprocal filter of effective degree at most 16 forces descent by 10, 20, 26 or 40. This holds for arbitrary lengths and spacings. In a hypothetical pair at **170**, let $u,v$ denote the degrees over the fields of 5 and 17 elements. Each orientation must satisfy $u,v\ge17$ and $5^{84-u}17^{84-v}\le84!$. Reversal sends $(u,v)$ to $(169-u,169-v)$.

Two successive ranks detect a primitive filter. The Smith factors of the prefix matrix give the exact threshold for lifting it through powers of the prime. Lean verifies the one-modulus and two-modulus factorial bounds, the prime cutoffs and the joint degree exclusions from the filter equations. Two searches agree on all 87 degree and prime combinations. The finite search and descent are separate from the Lean proof.

[Paper](prefix/prefix.pdf) · [LaTeX](prefix/prefix.tex) · [arXiv source](prefix/prefix-arxiv.zip) · [Searches, records and verification scope](prefix/) · [Lean joint bound](prefix/Simultaneous.lean)

## Rank and reduction modulo three

Let $s$ count the nonzero rotation parameters after reduction modulo three. Through $s\le9$, the attainable lengths are exactly $2^a10^b26^c$ with $a+4b+9c\le9$. A pair at **170 requires at least eleven** such parameters. At 272 all 10,752 modular assignments would force a shorter pair at the excluded length 136.

For any direct sum of two sets giving the whole interval, rank at most three of the signed coefficient matrix over any field of characteristic different from two forces a unique product on those sets. This recovers two shorter pairs. If the delay list splits into blocks of at most nine whose subset sums give a direct sum, the length belongs to the classical family at any size.

[Paper](modthree/modthree.pdf) · [LaTeX](modthree/modthree.tex) · [arXiv source](modthree/modthree-arxiv.zip) · [Traversals and exact lags](modthree/) · [Lean case list](modthree/Coverage.lean) · [Prior work](status-2026-12-16.md)

## Rational rotations

Write the normalized pair as a product of delays and rational rotations. A parameter outside $\{0,1,-1\}$ is exceptional. With exactly two exceptions the lengths are **precisely** $25\cdot2^a$ for $a\ge2$. Both exceptions have magnitude $1/2$ and sit in disjoint equally spaced triples.

The original lower bound of three parameters with an odd divisor greater than one in their reduced denominators at odd part 85 has since been [raised to four](threepoles/). Some denominator has a prime congruent to one modulo four outside the prime divisors of the length. The paper places no bound on the number of delays.

[Paper](rotations/rotations.pdf) · [LaTeX](rotations/rotations.tex) · [arXiv source](rotations/rotations-arxiv.zip) · [Independent checks](rotations/) · [Lean normalization](rotations/BinaryChain.lean) · [Prior work](status-2026-12-15.md)

## Integral spectra of mean three

A nonnegative integral Laurent polynomial with constant coefficient three belongs to one of four explicit types. At the energy thresholds **15 and 51**, the normalized squared norm of a congruence vector would have only one or three positive lags. In the three-lag case the two smaller ones add to the largest. A signed reduction at that largest lag must give mass one.

The paper also classifies the sets of at least four distinct positive integer frequencies whose cosine sum stays strictly above $-1-1/\sqrt{2}$. The three optimizers were previously reported. The separation bound holds for all sizes and unbounded frequencies.

[Paper](spectra/spectra.pdf) · [LaTeX](spectra/spectra.tex) · [arXiv source](spectra/spectra-arxiv.zip) · [Exact certificates](spectra/) · [Lean proof](spectra/GolaySpectrum.lean) · [Prior work](status-2026-12-15.md)

## What the congruence lattice determines

For any short solution, its common support is determined up to translation and reversal by the Hermitian form of the congruence. The classification covers positive definite unimodular forms of rank two over the integral Laurent ring that represent two. An explicit construction also gives examples of arbitrarily large minimum.

For a hypothetical pair at **170**, the form at modulus 85 retains the mirror support. Its ordinary cyclic reductions at divisors of 170 depend only on the period.

[Paper](hermitian/hermitian.pdf) · [LaTeX](hermitian/hermitian.tex) · [arXiv source](hermitian/hermitian-arxiv.zip) · [Proofs and verification](hermitian/) · [Lean support theorem](hermitian/SupportInvariant.lean)

## Primitive pairs through weight 19

The classification has no length cutoff. There are 15 primitive classes at weight 16 and 12 at weight 17. Their largest reduced lengths are 29 and 33. A fixed weight-17 support and its reflection cover at most $17/18$ of an interval in a disjoint packing. This bound is sharp.

For a binary pair, an integral solution of energy 26 at modulus 13 forces descent by 26. Energy 34 at modulus 17 is impossible at any length. At **170**, the weight-85 disjoint split would have to be primitive. This leaves the unrestricted case open.

[Paper](ternary/ternary.pdf) · [LaTeX](ternary/ternary.tex) · [arXiv package](ternary/ternary-arxiv.zip) · [Traversals and records](ternary/) · [Lean packing theorem](ternary/WeightSeventeen.lean)

## Skew and symmetric rows

A ternary complementary pair with a nonzero row that changes sign under reflection has weight four. This answers **Conjecture 4 of Craigen and Koukouvinos**. Lean derives the classification from the ordinary lag equations. A symmetric row at a nonsquare weight above two forces weight five.

At length **170**, the two disjoint rows of weight 85 together must each avoid both reflection symmetries, even allowing the central entry of a skew row to vary. These exclusions leave existence at 170 open.

[Paper](skew/skew.pdf) · [LaTeX](skew/skew.tex) · [arXiv package](skew/skew-arxiv.zip) · [Checks and prior work](skew/) · [Lean classification](skew/SkewConjecture.lean)

## When a congruence detects an integral factor

For an odd divisor $d>1$ of the length, a nonzero integral solution to $XB-YA=0$ modulo $d$ has coefficient energy at least $2d$. Equality is equivalent to an integral product with a left factor of norm $2d$. The factor is unique up to signed shift and perpendicular. The least odd energy is $d^2$. Lean checks these claims from the original lag equations.

At $d=5$, equality forces a binary Golay pair at one tenth the length. The preprint counts all pairs giving this descent using complementary arrays. At **170**, any hypothetical pair would have to miss equality at *both* proper odd divisors 5 and 17. Its disjoint column of norm 85 could have no nontrivial integral factorization.

[Paper](short/short.pdf) · [LaTeX](short/short.tex) · [arXiv package](short/short-arxiv.zip) · [Independent checks and formal scope](short/) · [Lean factor criterion](short/Factor.lean)

## When a polynomial congruence gives a shorter pair

Let $(X,Y)$ be a binary Golay pair of length $n>2$. If another binary Golay pair $(A,B)$ of length $L$ satisfies $XB-YA=0$ modulo $n$ coefficient by coefficient, it yields a shorter pair of length $L/n$, or $2L/n$ in a specified interval case. When $n=2m$ with odd $m>1$, the modulus can be reduced to $m$ and all binary solutions, including the noncomplementary ones, are concatenations of four explicit blocks.

At length **170**, testing the ordinary lag sums modulo 85 suffices to test exact complementarity. This equivalence uses only the two input sign rows. The proof is checked in Lean. Existence at 170 remains open.

[Paper](division/division.pdf) · [LaTeX](division/division.tex) · [arXiv package](division/division-arxiv.zip) · [Verification scope](division/) · [Lean proof for odd half-lengths](division/ModularOdd.lean)

## Short gaps at all lengths

Normalize the two rows to agree at site zero. If one through five sites are missing within the agreement span, there are exactly 15 choices of length and agreement set and 712 ordered pairs in all. **No pair has exactly five missing sites**, even allowing them to be separated. The count includes lengths through 104 and the exclusion covers all larger lengths.

With two intervals of agreement and odd half-length $m$, a gap $y>1$ must be odd and at least 27. Writing $m=4ky+1$, the bound $k<32y^2+80y+160$ holds for every such gap. It comes from a fixed periodicity identity on a progression of signs.

[Paper](gaps/gaps.pdf) · [LaTeX](gaps/gaps.tex) · [arXiv package](gaps/gaps-arxiv.zip) · [Counts, examples and coverage](gaps/small.jsonl) · [Reproduction and Lean scope](gaps/) · [Independent calculation](gaps/audit/verify.py)

## When can the agreement set be compressed?

Let the agreement positions of a pair of length $2m$ be $s_0<\cdots<s_{m-1}$. If equal differences $s_j-s_i$ always give equal differences $j-i$, **all runs of agreement and disagreement have the same length**. Conversely these equal blocks allow a descent to length $m$ by grouping complete lag equations. The equal-block descent is due to Borwein and Ferguson. The necessity proof uses a determinant reduction for signed arrays.

For odd $3\le d\le m$, the agreement set cannot fit in $(d+1)/2$ consecutive residue classes modulo $d$, with the sole exception $(m,d)=(5,3)$. At least four classes modulo five occur for $m\ge5$. For odd $m\ge7$, no four-term progression of nonzero step modulo seven contains the agreement set.

[Preprint](compression/compression.pdf) · [LaTeX](compression/compression.tex) · [arXiv source package](compression/compression-arxiv.zip) · [Proof scope, Lean and independent checks](compression/)

### Equal differences in any order

For lengths four times an odd integer, the same equal-run criterion holds for **any permutation** of the sites onto a consecutive interval preserving equal differences. More generally, all mirror masks admitting a nonaffine rational label that preserves equal differences can be generated by rounding multiples of a single slope. At odd half-lengths $m\le255$ the agreement set of a Golay pair admits such a label only at $m=5$. This rules out a type of structure, leaving pairs with only affine labels untested.

[Second preprint](compression/rounding.pdf) · [LaTeX](compression/rounding.tex) · [arXiv source package](compression/rounding-arxiv.zip) · [Enumeration records, replay and Lean scope](compression/#equal-differences-in-binary-golay-agreement-sets)

## Products and complementary arrays

If the agreement mask repeats a block of length $L$ exactly $M>1$ times and the block polynomial is coprime to $1+x+\cdots+x^{L-1}$ over the binary field, **the pair is a product of binary Golay pairs of lengths $L$ and $M$**. Here $L$ must be twice an odd number and $M$ must be even. The proof recovers the signs for every even multiplicity, including when distinct coordinate differences give the same ordinary lag. In particular, repeating such a block 164 times is impossible.

A rank test also treats some blocks with nontrivial gcd. If $p$ is an odd prime for which $2,-1$ generate the units modulo $p$, then at length $2pM$, $M>1$, an agreement mask of period $2p$ has equal runs of size one or $p$, or the pair comes from factors of lengths $2p$ and $M$. Each possibility gives descent.

[Preprint](dyadic/dyadic.pdf) · [LaTeX](dyadic/dyadic.tex) · [arXiv source package](dyadic/dyadic-arxiv.zip) · [Independent checks and Lean scope](dyadic/)

A binary Golay array of volume twice an odd number has at most one side longer than one. In particular, at length $4m$ with $m$ odd the only possible equal run sizes in an agreement mask are $1$ and $2m$. The earlier paper proves this and the inverse product theorem for $M\equiv2\pmod4$.

[Preprint](product/product.pdf) · [LaTeX](product/product.tex) · [arXiv source package](product/product-arxiv.zip) · [Direct checks and Lean scope](product/) · [Formal rectangle theorem from the binary norm](product/BinaryArray.lean)

### Arrays of volume four times an odd number

For odd $m$ with $2^k\equiv-1\pmod m$ for some $k$, every binary Golay array pair of volume $4m$ with at least two nontrivial sides has **exactly two**. Both side lengths $d,q$ are twice odd. The array pair is a product of sequence pairs of lengths $d,q$, with $g(d)g(q)/2$ ordered outputs on labelled axes. Here $g$ counts ordered binary aperiodic sequence pairs. This covers all classical volumes with 2-adic valuation two. At volume 676 the count for the $2\times338$ shape remains $4g(338)$.

The paper answers both [array questions of Jedwab and Parker](https://www.sfu.ca/~jed/Papers/Jedwab%20Parker.%20Golay%20Complementary%20Arrays.%202007.pdf) in that range. Corollary 6.1 counts sequences with a specified common run length of agreement and disagreement at length $8m$.

[Preprint](rectangle/rectangle.pdf) · [LaTeX](rectangle/rectangle.tex) · [arXiv source package](rectangle/rectangle-arxiv.zip) · [Integer checks and Lean scope](rectangle/) · [Formal specialization](rectangle/Specialization.lean)

## A necessary condition at every odd prime

At every odd prime divisor of a least length outside the known family, both factor orientations must have **effective degree at least 17**. Cancel reciprocal factors, then divide the occupied exponents by their common spacing. The [prefix proof](prefix/) covers degree 16. The earlier proof through degree nine and its formal block checks are linked below.

[Lean descent theorems and replay](lean/filter-verification.md) · [Companion paper](filter-descent.pdf) · [LaTeX](filter-descent.tex) · [All-prime classification](global_filters.md) · [Degree-nine proof and reproduction](degree9-filters.md) · [Lean proof for all 32 listed filter/root cases](lean/degree-nine-verification.md) · [Seed factor orders](block-factor-orders.md) · [Prime-five integer norms](p5-filter-study.md) · [Prime-thirteen block languages](p13_filters.md) · [Sparse filters at arbitrary degree](sparse-filters.md)

Both factor orientations must also have **at least five nonzero coefficients** at every odd prime divisor of a smallest outside-family length. Any four-term filter of a binary Golay pair forces the prime to be five and gives a smaller binary pair at $n/10$. The proof covers arbitrary degrees and spacings. [Reflected taps](reflected-five-equal.md) · [Midpoint taps](midpoint-strips.md) · [Asymmetric spacings, certificates and the two quartic reductions](tap-prefix-sat.md). For a Golay input at any odd prime other than five, [orthogonality forces at least six occupied terms](quaternary-rank.md). A [six-term filter](six-tap-primes.md) can occur only at the primes 5, 13 and 17. At every other odd prime, including 41 in the earlier length-164 analysis, each factor must have at least seven terms.

At the exceptional prime 17, a six-term filter must have degree at least 28 after dividing the exponents by their common spacing. The [degree-through-27 replay](six-tap-primes.md) covers 18,572,384 support and coefficient inputs. The [ternary trinomial theorem](ternary-trinomials.md) forces prime five for aligned trinomial filters. The same prime restriction holds for two translates of a three-point arithmetic progression with arbitrary occupied coefficients.

## Length 164 and descent at all odd multiples of four

The [complete exclusion](length164/) uses both agreement masks, obtained by comparing the first row with the second in forward and reversed order. The two remaining multiplicity patterns from the [earlier scan](length164/split.md) were exhausted in both factor orders. Separate traversals indexed by opposite masks recover the same 303 nonregular balanced pairs. The 18 higher-multiplicity cases add 2,332. The [sign certificates](length164/certified/signs.tsv) exclude 2,622 by parity, 12 modulo eight and one by the forced sum $-72$ at lag four.

The [descent preprint](length164/descent.pdf) proves that, for odd $m$, if both agreement masks of a length-$4m$ pair have equal or complementary halves, a binary pair exists at $2m$. The signed norm forces exact multiplicity sums at every self-reciprocal irreducible divisor of $J_{4m}$. [LaTeX](length164/descent.tex) · [arXiv source ZIP](length164/descent-arxiv.zip)

[Lean 4](lean/Search164.lean) derives the normalized reduction to length 82 or one of the 22 nonregular cases, including the polynomials and quotient equations. Lean separately checks all 2,635 sign exclusions in both orders and all 76 cases in a new replay at 82. Exhaustive native coverage remains outside Lean. [Commands and scope](length164/reproduction.md)

The [affine multiplier exclusion](length164/affine-multipliers.md) applies independently at 164, 202 and 226. [At every odd half-length greater than one](odd-affine-symmetry.md), both agreement masks have the same signed affine symmetries. At 202 and 226 only the identity and the complementing mirror can occur. At 164 an agreement mask admits [no integral-center reflection](length164/integer_reflection.md). At 178, 202 and 226 the [antipodal-pattern search](length178/README.md) excludes every nonidentity odd-order affine symmetry of either row’s antipodal products, allowing every center. At every odd half-length greater than one, either row’s [antipodal products differ from their reversal](antipodal-asymmetry.md). The [half-shift enumeration](length164/half_reflection.md) rules out every nonzero cyclic translation preserving or complementing either selector. Both selectors take both values in [each residue class modulo four](length164/residue_four.md). At odd half-length the [field trace criterion](antipodal-trace.md) characterizes the reversal differences compatible with the cyclic fold equations. At length 164 the antipodal-product reversal distance of either sign row belongs to $\{10,14,\ldots,74\}$. [Exact proof](length164/defect-lift.md). For even half-length, [palindromicity forces both agreement masks to repeat](even-half-antipodal.md).

The [dyadic moment argument](dyadic-moments.md) also constrains agreement masks at lengths divisible by powers of two. The [primitive selector count](primitive-selectors.md) and [eightfold reduction](eightfold.md) give finite search domains at length 136.

[Binary outputs of ternary complementary products](ternary-product.md) require equal factor supports after specified shifts and reversals. Symmetric supports give descent to two smaller binary lengths when the half-weights exceed one. A weight-ten factor gives descent by ten. The [seven published weight-13 seeds](weight13-product.md) give descent by 26 under arbitrary common dilation and disjoint relative translation.

## Exhaustive proofs at lengths 106, 122 and 130

Folding an agreement pattern across its two halves turns a necessary polynomial constraint into an affine system. At each length two implementations checked the entire fold space. They produced identical lists of pairs surviving the ordinary polynomial identity, and two integer sign tests rejected every pair.

| Length | Folds | Cubic lifts (ordered) | Exact selector pairs | Sign-parity rejections | Rejected by integer signs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 106 | 67,108,864 | 67,090,408 | 102 | 94 | 8 |
| 122 | 1,073,741,824 | 1,073,718,420 | 134 | 128 | 6 |
| 130 | 4,294,967,296 | 2,977,223,092 | 92 | 78 | 14 |

At 122, one implementation enumerated all folds separately. The other retained one fold per reciprocal pair and restored both orientations. The final six sign spaces had dimensions 2, 2, 21, 21, 28 and 28. All assignments failed. [Fold proof and reproduction](odd-fold.md) · [Length-106 list](certificates/106-selectors.tsv) · [Length-122 list](certificates/122-selectors.tsv)

At 130, which has composite half-length 65, exactly 2,977,309,629 folds were invertible. The two complete searches agreed on all 92 ordered selector pairs. Seventy-eight fail linear parity and the other 14 fail modulo eight. All 92 sign exclusions have Lean proofs. The exhaustive fold coverage is verified by executable arithmetic outside Lean. [Length-130 proof and replay](length130/README.md) · [Canonical selector table](certificates/130-selectors.tsv) · [Run record](certificates/130-run.json) · [Original shard outputs](certificates/130-checkpoints.tar.gz)

At 136, the reciprocal-factor search covered 69,524,783,104 primitive assignments. After descent tests and exchanging the two agreement selectors, it left 18,854 sign cases. Parity rejects 18,496 and the modulo-eight equations reject the remaining 358. The Lean kernel checked all 18,854 sign exclusions in both orders. The factor enumeration and comparison of table entries with theorem inputs use external code. [Kernel receipt and replay](lean/length136-verification.md). [Length-136 proof and replay](length136/README.md) · [Canonical signs](certificates/136-signs.tsv)

At 146, the exhaustive fold search covered 34,092,088,321 symmetry classes in 4,065 consecutive intervals. Its 71 surviving classes give 144 ordered agreement-mask pairs. The first sign-parity equations reject 140 and the modulo-eight test rejects four. The Lean kernel ties all 144 ordered rows in the archived table to proofs excluding the original binary inputs. The exhaustive traversal of orbit representatives and affine fibers used external code. An independent CPU implementation matched 1,912,602,624 ascending classes and 17,562,625 classes in three distant intervals. [Mathematical reduction and executable replay](length146/README.md) · [Certified intervals](certificates/146-checkpoints.tar.gz) · [Run receipt](certificates/146-run.json) · [Sign inputs](certificates/146-selectors.tsv) · [Lean scope](length146/sign-replay.md).

Run `python3 finite_lengths.py 169 --rows` to print and directly verify witnesses at all 17 positive lengths in the range. The first unsettled candidate is 170. [Positive witnesses and range check](finite_lengths.py) · [Length-164 exclusion](length164/README.md).

The odd-fold method independently reproduced the known exclusions at 58, 74 and 82.

[The quadratic sign test](quadratic-signs.md) reduces the remaining integer enumeration to eight assignments per surviving pattern at 106 and 122.

For [two runs of agreement](two-intervals.md) and odd half-length $m$, a gap of $y$ positions passes the selector identity exactly when $y$ is odd and $4y$ divides $m-1$. At even half-length the partner selectors have an explicit periodic description. For odd half-length $m=4ky+1$ and $1\le k\le6$, [the sign classification](two-interval-rigidity.md) leaves only the length-10 and length-26 witnesses at $y=1$. For every fixed $k$, [an explicit upper bound](two-interval-operator.md) limits the possible odd gaps $y$.

### A single reflected change

For length $2p$ with $p>1$, replace one site $i$ by $2p-1-i$ in the agreement set. Starting with the first $p$ positions gives only lengths **4, 10 and 26**. Starting with the even positions gives only **4 and 10**. For either shape, divisibility by 64 at every nonzero lag implies ordinary cancellation. The [preprint](swaps/swaps.pdf) determines every allowed displacement at moduli 8, 16 and 32 and counts the ordered pairs at modulus 16.

The proof extends the [fixed-distance restriction](single-swap.md), the [unit displacement calculation](near-interval.md) and the [centered alternating case](near-alternating.md). It identifies the modulus-32 family of Eliahou and Kervaire in the first shape and gives a converse with the agreement set fixed. At length 52, displacement 13 gives 32 ordered pairs modulo 16. Every one has combined lag sum $-16$ at lag eight.

[LaTeX](swaps/swaps.tex) · [arXiv source package](swaps/swaps-arxiv.zip) · [All 32 pairs](swaps/length52.txt) · [Independent checks and Lean proofs](swaps/)

At every length greater than 10, [each residue modulo three must contain both an agreement and a disagreement](residue-three.md), including after reversal of either row. Lengths 4 and 10 realize the exceptions.

## Lengths 116 and 148

The proof compares agreement with a second row before and after reversing it. A polynomial identity over the two-element field forces either descent to half the length or one of two explicit support templates. The shorter lengths 58 and 74 were previously excluded. Independent implementations solve for the possible partitions of each template, then test all feasible sign choices. The search covers all binary rows at both target lengths.

| Length | Normalized templates | Partitions needing sign tests | Rejected by sign parity | Rejected by exact lag |
| ---: | ---: | ---: | ---: | ---: |
| 116 | 32,768 | 90 | 89 | 1 |
| 148 | 524,288 | 667 | 666 | 1 |

Run these commands from this folder with Python 3.10+ and a C++17 compiler supporting unsigned 128-bit integers. The shared library accelerates the Python lag-parity formulation. Omitting `--library ./search4p_filter.local.so` uses pure Python. The independent C++ program solves the ordinary polynomial-product equations.

```sh
c++ -std=c++17 -O3 -shared -fPIC search4p_filter.cpp -o search4p_filter.local.so
python3 search4p.py --library ./search4p_filter.local.so 5 13 29 37
c++ -std=c++17 -O3 check4p.cpp -o check4p.local
./check4p.local 116
./check4p.local 148
(cd lean && lean -DwarningAsError=true SelectorIdentity.lean)
(cd lean && lean -DwarningAsError=true Length116.lean)
tectonic paper.tex
```

The runs at primes 5 and 13 are controls. They recover the known primitive length-20 class and verify a regular length-52 pair. Both production runs close all residual sign cases. The manuscript gives the hypotheses and proof for the template reduction. [Published smaller-length classification](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf)

[Mirror.lean](lean/Mirror.lean) proves the all-length mirror and evenness rules from the exact binary complementarity predicate. [OddFold.lean](lean/OddFold.lean) verifies the central-bit calculation in the cubic lift. [FromGolay.lean](lean/FromGolay.lean) now proves the ordinary selector polynomial identity directly from the original binary and complementary hypotheses at every length greater than one, building on [SelectorIdentity.lean](lean/SelectorIdentity.lean). [Length116.lean](lean/Length116.lean) checks the order of 2 modulo 29 and lag regrouping for two length-116 compressions. These proofs use standard Lean 4.19.0 foundations. The complete template derivation, exhaustive enumeration, and full finite nonexistence theorems remain outside the Lean proof.

## Status checked 20 December 2026

The [current source check](status-2026-12-20.md), [19 December review](status-2026-12-19.md), [17 December review](status-2026-12-17.md), [16 December review](status-2026-12-16.md) and [15 December review](status-2026-12-15.md) located no verified prior resolution of the unrestricted question or independent earlier exclusion at 164. The [14 December review](status-2026-12-14.md) includes 212 and 244. The [12 December review](status-2026-12-12.md) records the earlier search. The [December 11 record](length164/split.md#sources-and-status-on-11-december-2026) documents the earlier boundary.

The [research plan](../../RESEARCH_PLAN.md#m10) asks for a binary pair at positive length outside the products of 2, 10 and 26, or a universal proof of exclusion. Schmidt describes the known family and the finite exclusion in §5 of [Sequences with small correlation](https://arxiv.org/abs/1602.03722). Borwein and Ferguson carried out the [search through length 100](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf). Jedwab identifies 106 as the first open length in [What can be used instead of a Barker sequence?](https://www.sfu.ca/~jed/Papers/Jedwab.%20Barker%20Sequence%20Alternatives.%202008.pdf).

A 3 December 2026 status check found no all-length resolution. Edmondson, Seberry and Anderson listed 146 and 164 among the unsettled binary aperiodic lengths in 1994. [Historical list, p. 353](https://doi.org/10.1090/S0025-5718-1994-1203733-8). Wang constructs binary pairs from known seeds, and the December half-compression result treats periodic pairs and the row sums of classical aperiodic pairs. [Wang](https://arxiv.org/abs/2606.17651) · [Half-compressions and joint realization](https://arxiv.org/abs/2612.04384)

Searches for binary Golay lengths, aperiodic length 106, recent constructions and a proof of the length conjecture located no resolution of the exact question. The [length-90 construction](https://arxiv.org/abs/2408.15611) and the four [length-106 constructions of Wu and Peng, Theorem 1](https://hexagonmath.org/pdf/2611.01342v1) use periodic correlations. For a row of length n write C(k) for its ordinary, nonwrapping autocorrelation. At lag k between 1 and n−1 the periodic sum is C(k)+C(n−k). Cancellation of this sum allows its two terms to be nonzero. The exhaustive aperiodic exclusion at 106 is consistent with the periodic examples.

Two summaries give a conflicting endpoint for the finite search. [Eliahou’s ArasuFest slides, slide 21](https://cargo.wlu.ca/ArasuFest/ArasuFest_talks/Shalom_Eliahou.pdf) state 106 inclusively. [Remark 3.12 of *Amicable T-matrices and Applications*](https://www.collectionscanada.gc.ca/obj/thesescanada/vol2/002/MR93756.pdf) gives the same bound and cites a handbook chapter. [Eliahou and Kervaire, p. 24](https://morfismos.cinvestav.mx/sites/default/files/Upload/vol07-n2-2.pdf) explicitly identify 106 as undecided, and [Eliahou’s later account](https://paisajes.matcuer.unam.mx/spip.php?article6452=&id_forum=18617&lang=es) gives 105 as the verified bound and names 106 as the first open case. Our status check located no earlier primary computation or proof excluding all length-106 pairs. The exhaustive calculation described above supplies a checkable exclusion.

[Reciprocal factor search](even-factors.md) reduces the parity problem at every multiple of four to factorizations of $J_n$ and binary linear systems. [Odd-prime factor restrictions](prime-factors.md) give complementary necessary conditions over finite fields.

## Search over both rows

Lean reads the three archived TSV files and proves that no binary aperiodic pair has any of their listed selectors. The theorem covers all 102, 134 and 92 records, respectively. At lengths 106 and 122, the two hardest orientations require an integer lag-four contradiction. At length 130 the two low bits of the sign equations suffice. The all-length selector identity is also formalized. The deduction of the complete normalized fold search from that identity and the exhaustive computation of the three lists remain outside Lean. [Length-106 and length-122 archive theorems](lean/EarlierSignArchives.lean) · [Length-130 archive theorem](lean/AllSigns130.lean)

To regenerate and kernel-check all sign certificates with the pinned Lean toolchain, run from this problem directory:

~~~sh
cd lean
python3 generate_sign_parity.py
python3 generate_sign_parity.py --length 122
python3 generate_sign_parity.py --length 130
python3 generate_quadratic_signs.py ../certificates/130-selectors.tsv > QuadraticSigns130.lean
python3 generate_earlier_signs.py 106 ../certificates/106-selectors.tsv > EarlierSigns106.lean
python3 generate_earlier_signs.py 122 ../certificates/122-selectors.tsv > EarlierSigns122.lean
for module in Golay Mirror SelectorIdentity FromGolay SignParity SignParity122 SignParity130 QuadraticSigns MajoritySigns EarlierSigns106 EarlierSigns122 QuadraticSigns130 SignArchive EarlierSignArchives AllSigns130
do
  LEAN_PATH=. lean -j1 -s 65536 -DwarningAsError=true -o "$module.olean" "./$module.lean" || exit 1
done
~~~

[Agreement patterns and disjoint-support sign lifting](selector-search.md) gives an exact reduction for all lengths twice an odd integer. It excludes palindromic first-half agreement patterns at all such lengths greater than two. It also tests bounded families at 106, 122 and 130 without prescribing either binary row. Lean checks supporting arithmetic. The full existence question is unchanged.

## A construction that descends at every length

A quaternary complementary pair can be encoded by replacing each entry with two binary signs. [The Gray-interleaving argument](gray-projection.md) proves that this conversion gives a binary complementary pair of length 2m only when a binary pair can also be constructed at length m. Equivalently, a binary complementary array pair with two rows and m columns exists exactly when m is a binary Golay length. This rules out the specified conversion as a source of the smallest outside-family length.

## A restriction on rational lattice constructions

For a pair of length $2^a p$ with odd prime $p\ne5$, some normalized rotation parameter must have a denominator containing a prime $r\equiv1\pmod4$ absent from the length. In particular a lattice construction with only dyadic parameters cannot produce such a pair. The length-26 seed demonstrates why the denominator hypothesis matters. [Proof and exact controls](lattice-restriction.md)

[An odd denominator occurring at one stage](single-denominator.md) forces reflected stage parameters modulo its odd prime factors. At every length with odd part 65, the only possible isolated non-dyadic parameter is $\pm1/5$.

## Interleaving published base sequences

[base_interleave.py](base_interleave.py) tests four-row interleavings from 38 published base-sequence witnesses. It checks the input correlations and all output lags for any candidate. The length-10 control recovers 24 pairs. Signed permutations, reversals and alternations of the specified source records produced no witness at 122, 130 or 146. The exhaustive fold calculations above cover all pairs at 122 and 130. [Source records, Section 2 and Tables 4 and 6](https://arxiv.org/abs/1003.1454)

## Halving known products

A Golay pair of even length supplies four binary rows of half the length by taking the even and odd entries of both rows. The even-lag equations give a complementary quadruple of these shorter rows. Two of them, or one of them with a different mate, might have produced a new binary Golay length.

[deflate.py](deflate.py) builds the ordinary Turyn products in both orders from all 128 length-10 and all 64 length-26 binary pairs, using the seeds in [Borwein and Ferguson, Theorem 1.2](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf). It also builds all ordered 26-by-26 products. Every distinct product passes the full nonwrapping autocorrelation check before its parity layers enter the test. The products yield 2,048 distinct rows at length 130 and 512 at length 338. At either length, every such row exceeds the necessary spectral bound at an exactly checked rational point on the unit circle. Thus none admits a binary mate, even allowing rows from outside the construction. Rows with the same autocorrelations have identical squared spectral norms, so one certificate per distinct autocorrelation vector suffices. There are 512 such vectors at 130 and 128 at 338. Run `python3 deflate.py` to reproduce the checks. Both target lengths have fewer factors of 2 than would be needed to realize their odd parts using 10 and 26.

## An arithmetic restriction on every possible row at 106

For a binary row x put X(z) = Σ xⱼ zʲ. The Laurent product X(z)X(1/z) has constant coefficient n and coefficients Cₓ(k) at both exponents ±k. Thus complementarity gives |X(z)|²+|Y(z)|²=2n everywhere on the unit circle. At z=1 and z=−1 the two row values are even integers and their squares sum to 212. Dividing both by 2 reduces this to the squares summing to 53. Checking 0² through 7² gives only 2²+7². Hence each of the two evaluations gives absolute row values 4 and 14 in some order.

Write E and O for the sums of the 53 even-indexed and 53 odd-indexed entries of one row. Both sums are odd. If |X(1)|=|X(−1)| then E+O=±(E−O), forcing O=0 or E=0. Consequently the two evaluations of this same row have absolute values 4 and 14. Taking half their sum and half their difference proves **{|E|,|O|}={5,9}**. This applies to either row, with no hypotheses on the mate beyond binary complementarity.

For either parity layer write its index as t in the field of 53 elements. Suppose its signs are invariant under t ↦ c+u(t−c), for any center c and any element u of order 13. Every noncentral orbit has size 13, so the layer sum is congruent to its central sign modulo 13. None of ±5, ±9 is congruent to ±1 modulo 13. This rules out the entire symmetry class, including different centers in different layers and arbitrary signs on the other layer. It also rules out invariance under a group containing such a multiplier. A count sharpens this restriction. Negate a layer for counting purposes so its sum is positive. The number of negative signs is 22 for sum 9 and 24 for sum 5. For a multiplier of order h dividing 52 this count must be 0 or 1 modulo h, according to the central sign. Thus h divides 22 or 21 in the first case, and 24 or 23 in the second. The layer of magnitude 9 permits only h=1,2, and the layer of magnitude 5 permits only h=1,2,4. Even after fixing E=9 and O=5 there are binomial(53,22)·binomial(53,24) possible first rows before other constraints.

The same evaluation gives an infinite restricted exclusion. Let n=2p for an odd prime p≥7. Suppose each of the two parity layers of one row is constant on the translated quadratic residues and on the translated nonresidues modulo p, allowing an independent center and central sign. Each layer sum then has absolute value in {1,p−2,p}. The bound at ±1 gives |E|+|O|=max(|E+O|,|E−O|)≤2√p. A large layer would give at least p−1>2√p. Both layer sums must therefore have magnitude 1. At one of ±1 this row vanishes, so the mate has integer value with square 4p, impossible for prime p. This excludes every binary mate for this construction at every such prime. The hypothesis that both layers have the indicated symmetry is essential to the argument.

## Fixed-row search and proof of coverage

The input for each published pair is a 106-bit mask defining A(j)=1−2 bit(j). The paper defines B(23j+h)=ε(−1)ʲ A(j), indices modulo 106. For each mask [search.cpp](search.cpp) tests A(si+t) for each unit s in [1,52] and all 106 offsets t. There are 26 steps per mask and 11,024 indexed searches in total. Units in [54,105] follow by reversing a length-106 row, with the offset adjusted. Reversing preserves every aperiodic autocorrelation. Negation preserves it too, and alternation multiplies the correlation at lag k by (−1)ᵏ, so alternating both rows preserves existence of a mate. Every unit modulo 106 is odd. Substituting the inverse affine map in the formula for B therefore expresses every affine ordering of B as a signed alternating affine ordering of A. The search covers those rows as well.

For fixed x, set T(k)=−Cₓ(k). Normalize y₀=1 by global negation. At depth d fill indices d and r=n−1−d with all possible signs. For k=r the contributing index pairs are exactly (i,i+r) with 0≤i≤d. Both endpoints of each product are assigned. A mismatch with T(r) rules out every completion of that branch. Otherwise descend until all indices are assigned and check every positive lag. Induction on the number of remaining coordinates proves exhaustive coverage. The program first compares its decisions for every binary row through length eight with direct enumeration of every possible mate. For each of the four published masks it then reports 2,756 tested orderings and zero mates.

There is also a short independent obstruction for each of the eight original row orderings. [spectral.py](spectral.py) evaluates the row polynomial at a rational point on the unit circle using Gaussian integer arithmetic. In published order, the floors of the two squared norms are (215,320), (228,218), (362,577) and (256,402). Each exceeds 212, whereas a mate would make the two nonnegative squared norms sum to 212.

## Where a roots-of-unity descent stops

[roots.py](roots.py) gives two rows of 32 signed residue sums. Their cyclic autocorrelations add to 212 at zero and zero at every other residue. Taking the discrete Fourier transform of that autocorrelation identity gives |X(z)|²+|Y(z)|²=212 at **every 32nd root of unity**. Each residue sum has the parity and magnitude required to fill its class with signs at length 106, and the script constructs the corresponding binary rows. This is an exact feasibility witness for that relaxation. Its displayed lift has combined aperiodic lag-one correlation 82.

In fact, no arrangement of the signs within these particular residue classes can give a pair. Write Dⱼ=xⱼyⱼ. At lag k the summand xᵢxᵢ₊ₖ+yᵢyᵢ₊ₖ is nonzero precisely when DᵢDᵢ₊ₖ=1. Cancellation forces the number of nonzero summands to be even, since each equals ±2. Hence the product of DᵢDᵢ₊ₖ over i=0,…,n−k−1 is (−1)ⁿ⁻ᵏ. Dividing the identities at k and k+1 (using the empty product at n) gives DₖDₙ₋₁₋ₖ=−1 for 1≤k<n. Reflection gives the same rule at k=0. For n>1 this is Golay’s mirror rule, proved in [Borwein and Ferguson, Proposition 2.1(ii)](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf).

Reflection about index 105/2 interchanges residue classes 16 and 25 modulo 32. In class 16 the row sums are 3 and −3 on three positions, forcing D=−1 throughout. In class 25 the sums are −1 and 3, forcing just one positive product. The mirror rule requires three. Thus a proof or search using these root conditions alone loses a constraint that already decides the fate of this entire branch.

## Reproduction and scope

Run from this folder with Clang or GCC (unsigned 128-bit integer support), Python 3, and Lean 4.19.0.

```sh
c++ -std=c++17 -O3 search.cpp -o search.local
./search.local
python3 spectral.py
python3 roots.py
(cd lean && lean Golay.lean)
```

[Golay.lean](lean/Golay.lean) states the full question as a proposition and verifies the inverse affine index, a failing lag of each raw pair, and the pruning lemma for every row length. It also checks the arithmetic restriction on layer sums given the two spectral identities, the layer-sum equations and parity. The deduction of those hypotheses from complementarity is proved above. Its kernel proofs use standard Lean foundations. The reported axiom dependencies are propext, Quot.sound and, for the layer arithmetic, Classical.choice. The C++ branch enumeration and spectral arithmetic run separately. The later fold search covers all rows at 106. An all-length nonexistence proof would additionally need a uniform restriction or a complete descent to the generating lengths.

The four periodic constructions belong to Wu and Peng.
