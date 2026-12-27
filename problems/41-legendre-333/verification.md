# Verification and scope

Run commands in the directory containing this file. In the source archive
that directory is `anc/`. Keep it next to the TeX sources. In the repository
it is the problem directory, with the TeX sources under `paper/`.

Use Python 3.10+
with assertions enabled. A C++17 compiler with the GCC or Clang builtins
for bit counts and trailing zeros is needed for the exhaustive searches.
The certificate checks use Python's standard library. For the searches use
a 64-bit environment with GCC or Clang supporting 128-bit integers. They
use exact or outward-bounded arithmetic for the exclusions. The exhaustive primitive norm check uses PARI/GP. The external
DRAT replay and Lean build have their own requirements below.

## Start with the certificates

```sh
python3 -B code/replay.py
```

The default run recomputes the small catalogues, arithmetic certificates,
representative and orbit counts, lattice tests and rank checks. It reads
the large search transcripts, checks their coverage data and verifies the
archived sign examples. Some of the polynomial, ideal and integer-vector
checks take substantial time even here. A match to a recorded hash
establishes file identity. Checking that every omitted branch was
legitimately discarded requires the corresponding proof and enumeration.
The default command does not launch those large C++ jobs, Lean or DRAT.

To test the two sign checkers on a real example first, run

```sh
python3 -B code/check_pair.py --self-test
python3 -B code/check_partial.py evidence/witnesses/trivial.json
python3 -B code/check_pair.py evidence/witnesses/trivial.json
```

The first two commands should succeed. The third should exit with status
1. The two full arrays have the required sums, proper compressions and
nonunit lags, but fail 172 unit lags. In particular lag two is 14.
All the [lag values](evidence/lags.json) are integers. For any proposed
full solution use

```sh
python3 -B code/check_pair.py candidate.json
```

This accepts a JSON list of two arrays, each containing exactly 333
integers in $\{-1,1\}$. Index zero comes first. The direct product
test prints both sums, the 333 correlations starting with lag zero and
every failed nonzero lag. Success requires both sums one and every lag
correct. [check_partial.py](code/check_partial.py) counts ordered pairs
of negative positions independently and tests the affine groups.
[graphs.py](code/graphs.py) also uses intersections of cyclic bit sets
for the graph actions.

## Replay the enumerations

```sh
python3 -B code/replay.py --help
python3 -B code/replay.py --proof --catalog
python3 -B code/replay.py --transfer --trace-colors
```

Combine switches to pay for the default checks once. The last two commands
are examples. `--all` selects every group below. Use a writable cache
directory with ample space. The default is `.replay/exact/` and
`--cache PATH` selects another. Use a single invocation for a given
cache. The driver stores the command, input and executable identities
through a SHA-256 digest, records the two output digests and marks a job
complete only on successful execution and the specified comparisons.
An interrupted job starts over, and complete unchanged jobs are reused.
A subsequent arithmetic assertion can still reject the outputs.
The selectors for the distinct order-three, orthogonal, additional
mixed and skew tests automatically request the catalogue.

| Switch | Calculation |
|---|---|
| `--proof` | Published subgroups, compression counts, coordinate reflections, order-nine descent, joins and the large individual group screens |
| `--eight-templates` | Regenerate all weight-eight residue pairs by two independent enumerations and check the 769 template classes |
| `--five` | Regenerate both six-list searches, compare every mask and run both joins for the five-residue exclusion |
| `--catalog` | Centering checks, profiles at nine, all 13 energy splits for two order-three words at 37 and the order-six subset |
| `--closest` | Independent distance check by enumerating vectors in the prescribed lattice cosets |
| `--descent` | One order-six symmetry at 111, mixed norm character tests and the reflection descent |
| `--quartic` | One order-four action at 111, including the alternate enumeration of 85 inputs |
| `--three-partner` | One order-three word at 37, independent checks on the ideal counts and partner words |
| `--correlations` | Order-three action on the two length-37 correlations without either word being fixed |
| `--erased-three` | Affine residue test from length 111 down to 37 |
| `--transfer` | Lifting the action back to 111 at the specified center, with two ternary and two terminal calculations |
| `--inversion`, `--inverted` | A reflected sign word paired with a symmetric partner, and a reflection and three-cycle on the same word |
| `--powers` | Order nine on the projected correlations |
| `--row37` | Both enumerations of pairs of complementary 37-sign rows |
| `--row-assembly` | Both searches of full sign arrays from repeated complementary rows |
| `--columns`, `--traces` | Column alignment calculations and low-trace tests at 167 |
| `--disagreement-actions` | Replay both sign searches for reflected disagreement sets with specified extra multipliers |
| `--exchange-lifts` | Recompute the two searches in the order-twelve interchange case |
| `--mask-lifts` | Recompute the eight searches for signs on larger reflected disagreement groups |
| `--binary-lines` | Both full sign searches at binary rank one over the field of size $2^{36}$ |
| `--masks`, `--core` | Binary run tests and multipliers on the erased words |
| `--graph-lifts` | Two complete graph searches with 28 partner phases and two implementations |
| `--phases` | Lifts of projections to signs for order six and the mixed symmetry tests |
| `--paley` | Character margins at 37, the power-256 obstruction and both censuses at 111 |
| `--paley-ten` | Recompute all 3,843 residual sign lists under common multiplier 10 with these margins and compare both solvers |
| `--lifts` | Fixed-projection tests on all sign words in the specified cases |
| `--distinct` | Different order-three groups, projection join and two sign-lift calculations |
| `--one-sign` | Regenerate the 29 short words and compare both sign programs on all 202 blocks of supplied projection tuples |
| `--one-affine` | Recover the cases with different centers from the length-37 catalogue and rerun all 16 mixed projection searches |
| `--one-moving` | Reconstruct the 4,691 additional projection records, including all retained valuation choices |
| `--one-primitive` | Include `--one-divisors` and test every assignment requiring further primitive ideal comparisons |
| `--one-divisors` | Reconstruct every surviving sign label and prove the asserted prime factorizations and local tests |
| `--lag-reflections` | Rebuild both lists and joins for additional lag reflections under a common order-three action, including the earlier tests on which the cover depends |
| `--orthogonal`, `--extra` | The reflection on the coordinate modulo nine paired with order three, with `--extra` including the first calculation |
| `--skew`, `--choices` | Skew words and the supplementary small-pattern tests |
| `--circle-lifts` | Recompute the full first-word search with line and circle colorings, then both partner tests |
| `--circle`, `--trace-colors` | Boolean functions of four circle characters and independent trace functions on the three classes |
| `--rotation` | Rotating template pairs |
| `--profiles` | Quadratic congruences at fixed projections in each graph profile |

The exhaustive runs are research computations. The full catalogue at
37 alone writes about 115 MB. Several stages use billions of trial
states. Some write large intermediate lists before eliminating the
candidates. Budget many CPU hours and multiple gigabytes of scratch
storage for a complete replay. Peak space and runtime depend on the
compiler, shared machine load and which groups are combined. The
`--workers N` option parallelizes only the distinct-action ranges.
The reported calculations were run in stages. No timing claim is
made for an uninterrupted invocation of `--all`.

## Released Boolean proofs

These eleven instances belong to Table 3 of
[Ramos, Hulak and de Queiroz, version 2](https://arxiv.org/abs/2607.20765v2).
Their files are separate from this source archive. For a clean replay take
the [v1.0.0 source](https://github.com/Arthur742Ramos/hadamard-668-multiplier-obstructions/tree/f4dd76828627b7fe9e180b4f2f8097e32b1f742d)
and [release](https://github.com/Arthur742Ramos/hadamard-668-multiplier-obstructions/releases/tag/v1.0.0).
The following commands use Git, curl, tar with Zstandard support, make
and a C99 compiler. Start from this guide's directory, using a fresh
directory for the source and a separate cache for the checker.

```sh
mkdir -p .replay
git clone --branch v1.0.0 --depth 1 https://github.com/Arthur742Ramos/hadamard-668-multiplier-obstructions.git .replay/rhq
git -C .replay/rhq rev-parse HEAD
curl -fL https://github.com/Arthur742Ramos/hadamard-668-multiplier-obstructions/releases/download/v1.0.0/proof-artifacts-v1.0.0.tar.zst -o .replay/proofs.tar.zst
python3 -c 'import hashlib,pathlib,sys; sys.exit(0 if hashlib.sha256(pathlib.Path(".replay/proofs.tar.zst").read_bytes()).hexdigest()=="49cc367a1cee8da1e10d662c68150eb6ae9b66a0ad21d80b4594d3a0a0749957" else 1)'
tar -xf .replay/proofs.tar.zst -C .replay/rhq
phase=.replay/rhq/lp333/proof_phase2
python3 -B "$phase/independent_audit.py" --output .replay/rebuilt-audit.json
make -C "$phase/tools/drat-trim" drat-trim
python3 -B code/audit_drat.py "$phase" .replay/drat
```

The source commit is `f4dd76828627b7fe9e180b4f2f8097e32b1f742d`.
The artifact has 198,965,505 bytes. The independent reconstruction
returned 11 records and `PASS`. In the tested release the original
`verify_artifacts.py` instead stopped looking for
`logs/lp333_id11_drat_trim.log`. That historical log was absent.

[audit_drat.py](code/audit_drat.py) checks the pinned input digests,
runs the release checker on each original formula and proof, and
compares the [new results](evidence/drat.txt). Columns are ID, formula
and proof byte lengths, process status, counts of the two terminal
messages, and outcome. Only the six immediate contradictions are
accepted with status one, and only with both `trivial UNSAT` and
`s VERIFIED`. The five other proofs require status zero and
`s VERIFIED`. A two-byte bogus replacement for proof 13 must fail.
Proof 21 alone exceeds 1 GB uncompressed. Retain the completed cache
if resuming. The independent group proof in the manuscript does not
depend on the Boolean encoder or any solver.

## What the witnesses establish

The arithmetic audit of Table 2 uses [audit_v2.py](code/audit_v2.py)
and [audit_values.cpp](code/audit_values.cpp). Its
[three row counts](evidence/audit-values.txt) distinguish the energy
cap from the two stronger complementary-energy tests. The
[subgroup record](evidence/audit.txt) uses the original Table A1 IDs.

### Individual order-nine action

1. [periods.py](code/periods.py) uses integer period arithmetic at 37
   and the Eisenstein relation at 3. It regenerates
   [29 targets](evidence/period-cases.txt) from all 85,184 initial arrays.
2. [tasks.py](code/tasks.py) expands the surviving pure marginals and
   prepares [120 finite-field inputs](evidence/jobs.txt).
   [trace_check.cpp](code/trace_check.cpp) starts from cyclic words,
   obtains norms by traces and Newton identities, and reconstructs the
   exceptional pure marginals by a separate reduction modulo 137.
   [field_check.py](code/field_check.py) checks the supplied periods
   via a cubic polynomial and verifies all 360 products.
3. [jacobi.cpp](code/jacobi.cpp) recomputes the six Jacobi sums and the
   18 coefficients' identities in the paper. The final 512-mask test
   and the integer identities are also checked in Lean.
4. [join.cpp](code/join.cpp) splits the columns to balance the two list
   sizes and tries four representative factor assignments.
   [recheck.cpp](code/recheck.cpp) uses negative counts, alternating
   columns and all eight assignments. Every hash match is tested with
   exact correlations. A hash collision can add a candidate. It cannot
   discard one, since all entries with the same key are retained.
5. [verify_joins.py](code/verify_joins.py) predicts the numbers of halves
   directly from the permitted column lists. It requires one record for
   each distinct input in both logs. A missing line, duplicate line,
   changed visit count and nonzero survivor count are each tested as
   negative controls on both logs. The raw C++ programs operate on
   streams. Their exit status alone cannot certify completeness.

The [primary log](evidence/job.txt) covers 480 assignments, 219,780,076
left visits and 307,303,936 right visits. It rejects 1,770 matches.
The [other log](evidence/recheck.txt) covers 960 assignments,
1,687,630,848 visits and 8,970 failed matches. This excludes symmetry on
one projected row in the stated theorem. It is not a search of all pairs.

### Whole individual groups

[symmetric9.cpp](code/symmetric9.cpp) checks possible length-nine words
of one row against arbitrary partners. The eight surviving inputs are
in [symmetric9.txt](evidence/symmetric9.txt). The two full-word
calculations use different choices of the row normalized by rotation.

- [symmetric.cpp](code/symmetric.cpp) uses the cyclic cosine table
  directly. It covers 22,684,903,840 choices by intersecting bit sets.
- [symmetric_alt.cpp](code/symmetric_alt.cpp) factors the real transform
  over the two CRT coordinates and combines different pairs of rows.
  It covers 22,348,840,672 choices. Ties in the chosen rotation account
  for the different counts.

[cosines.py](code/cosines.py) uses rational Taylor bounds. Independently,
[symmetric_check.py](code/symmetric_check.py) isolates every cosine by a
degree-166 polynomial, verifies counts by Burnside's lemma, reconstructs
the two survivors, and checks the prime obstructions. The degree-nine
norm is computed both by cyclic multiplication and by Newton identities.
The Fourier tests alone leave two possible individual rows.

### Distance and exact catalogues

[separation.py](code/separation.py) verifies the complete
[distance certificate](evidence/separation.json). It checks coverage of
the affine patterns, computes each real norm by fraction-free elimination
on the full circulant, verifies the Lucas certificates, and tests the
short vectors by divisibility and elimination modulo two. The norm-parity
step leaves 50 patterns. The 288 formal split-prime assignments include
four in the class that already fails the additional test at 73.
The short-vector inequalities have minimum slack 1,088.

The optional [closest.py](code/closest.py) independently enumerates
possible vectors for the same 288 assignments. Its lattice uses the
prescribed sum and linear congruences. The parity conditions fix a
coset modulo twice the lattice. Exact Gram determinants bound the
coefficient intervals from last to first. It does not use the short
vectors. The [opposite distance test](code/check_gap.py) tries nine
forms after identifying canceled singletons, with 217,032 tests.

[nine.cpp](code/nine.cpp) uses centered words and orbit counting.
[check_nine.cpp](code/check_nine.cpp) uses integer partitions and
direct minimization over the group. Both give the same totals per
power. For the length-37 calculation [thirtyseven.cpp](code/thirtyseven.cpp)
emits one representative per equivalence class and [check37.cpp](code/check37.cpp)
expands each one, checks all lags, tests distinctness under all 48
actions, and recomputes the size of every orbit. Its word and necklace
counts come from coefficient extraction and Burnside's lemma. The
[order-six calculation](code/six.py) at length 111 uses the ordered
three-class totals and verifies every surviving pair on the full cyclic
group of order 111.

### Later distance and classification checks

The early distance certificates give intermediate bounds.
[agreements.py](code/agreements.py) checks the agreement cases and the
six-disagreement calculation, including the
[24,940-class ledger](evidence/distance-six.json). To verify the
[new bound](paper/seven.tex), run

```sh
python3 -B code/seven37.py
python3 -B code/seven_columns.py
```

The [first checker](code/seven37.py) counts marked images, verifies the
[prime certificates](evidence/seven-primes.txt), evaluates the real
norms independently in a large prime field, and checks the complete
[ledger](evidence/seven.txt) of 461,452 affine classes. The last
5,343 classes have 11,360 assignments in total. For even residue
degree, the degree of the gcd cannot exceed the prime exponent in
the real norm. The test uses the degree itself here. The
[second checker](code/seven_columns.py) handles
[15 cases](evidence/seven-columns.json) at length 111 after cancellation
at length 37. The two minimum positive differences between the lower
bound and the squared length of a test vector are 1,056 and 5,658.
The [Lean argument](lean/Short.lean) covers the arithmetic inequality
from a given convolution witness. The ideal arithmetic and the
finite coverage checks are outside that argument.

The distance interval is **8 through 324**.
The order-three classification at length 37
combines [two fixed words](evidence/catalog37.txt), [exactly one fixed
word](evidence/three-partner.json) and [neither fixed word](evidence/correlations.json)
when the correlations are invariant. Upper bounds count possible ideals.
A complete list of distinct centered words attains the bounds before
filtering for the alphabet. The lattice discovery routine is therefore
unnecessary to establish completeness.

[transfer.py](code/transfer.py) checks alignment directly by integer
positivity on 1,331 orbit lists and both ranks for 36 translations of
each of the twenty survivors. Its [ledger](evidence/transfer.json)
also gives all 106 terminal lists and identifies the longer intermediate
files by digest. In `--transfer` the driver recreates these files,
checks the ternary lists independently, compares the final lists,
and checks all 22,498 exceptional singular systems by augmented minors.
Selecting `--catalog` in the same run adds a comparison with the four
constant-residue margin pairs in that catalogue. The proof of alignment
does not need that comparison.

The [linear trace calculation](code/linear_trace.py) records 15
candidates after screening. The replay uses two distinct enumerations.
Each candidate has an obstruction, either an odd valuation at a prime
fixed by conjugation or an exhaustive test on the ten possible partner
margins across the last two cases. Those margins are checked separately
by [literal lag calculations](code/check_trace_color.py).

### Residuals at unit lags

[residuals.py](code/residuals.py) evaluates the archived signs and
calculates the specified integer minors of the augmented matrices of
translates. [span_check.py](code/span_check.py) builds the matrices
again from bit intersections and literal CRT decimations. It uses
modular Hermite elimination with a modulus given by a nonsingular minor.
The two methods agree on every index and both ranks modulo three.
These are statements about a collection of actual examples and their
linear combinations. An affine combination need not be a sign pair.

## Discovery runs

The [full-row walk](code/walk.cpp) works on negative supports. Run it
with the [resumable driver](code/walk_search.py).

```sh
python3 -B code/walk_search.py --batches 9
```

Each batch has five separate starting conditions. The unrestricted one
uses ordinary swaps with only the two masses fixed. The others use literal
orbits of 73, 10, 121 or 211, including exchanges between one large orbit
and equally many singletons. An accepted zero requires rechecking all
332 lags. The driver checks each completed output by direct products and
independently by the negative supports. It saves the checked shard using
an atomic rename. Raising the batch count adds new seeds. The count is
the desired total including previous runs.

The [45 saved records](evidence/walk.txt) cover 16,800,000 iterations.
Each record gives the multiplier, seed, iteration budget, accepted moves,
step of the best state, sum of squared intersection errors on lag orbits,
the corresponding sum on lags 1 through 166 and the number of failed lags
in that half. [Best arrays](evidence/walk-best.json) are indexed by the
multiplier. All fail. There is no estimate here of the fraction of the
search space ruled out by these trials.

The [reflection](code/reflect_search.py) and
[spectral](code/rrr.py) searches are also exploratory. Their
[75 runs](evidence/reflections.json) and [36 runs at length
333](evidence/rrr.json) include starts without an imposed multiplier.
The latter search uses a relaxed-reflect-reflect iteration, related to
[Veit Elser's bit retrieval method](https://arxiv.org/abs/1601.03428).
Floating-point trajectories can differ. Every recorded sign output is
checked by integer calculations. Use the following for a local rerun.

```sh
python3 -B code/reflect_search.py --batches 15
python3 -B code/rrr.py
```

Increase the total batch counts to go past a completed walk or reflection
run. For the last program `--extra 1` adds nine trials to the base set,
reusing cached jobs. The shipped results suffice for checking the
reported candidates without duplicating these trials.

In a further [exchange Monte Carlo search](code/sign_temper.cpp),
each replica holds two full sign words. A move exchanges two unlike
entries of the same word with indices equal modulo $t$. Taking $t=1$
permits every such exchange. Transpositions within a residue class
connect all words with the same sums on those classes. At $t=37$ or
$111$ the run searches lifts of the specified margins. All nonzero
lags contribute to the objective through the sum of $e(s)^2$ on
$1\le s\le166$. Reversal of the lag gives the other half.

The [40 records](evidence/sign-trials.txt) each cover 20,275,200
proposals. The lowest score is 370 at seed 47500102, with 240 failed
nonzero lags. These trials give no nonexistence inference. To check
all records and the single-swap repairs at lengths 9 and 37, run

```sh
mkdir -p .replay
c++ -O3 -std=c++17 code/sign_temper.cpp -o .replay/sign_temper
python3 -B code/sign_trials.py .replay/sign_temper
```

To reproduce a run or extend it, use
`python3 -B code/sign_temper.py .replay/sign_temper .replay/temper 0 40 4400`.
The endpoints select a half-open range of trial numbers. For a fixed
sweep count, extend the second endpoint to add seeds. The driver
checks the recorded inputs and output before reusing a trial. The
trajectory uses floating point and can vary by platform. Acceptance
requires integer verification of both sums and all 332 lags. The
checker compares direct sign products with a separate tally of
ordered differences.

For the positive partial examples, [find111.cpp](code/find111.cpp) seeks
compatible projected words. [lift.py](code/lift.py) splits their three-sign
fibers. [axis.cpp](code/axis.cpp) combines six lists from the two words
and three residue classes, with sampled intermediate sums.
[mirror.cpp](code/mirror.cpp) uses the reflection in the 37-coordinate
and tests permutations of each three-row block. These programs search
for examples. The sign certificates are small enough to check directly
without their discovery histories.

## Complementary pairs among the 18 rows

`python3 -B code/row37.py` tests every representative in the
[three lists](evidence/row-pairs-37.txt), checks the two cosine
enclosures and compares the [row counts](evidence/row-orbits-37.json)
with the fixed-point formula. To recompute the lists directly use
`python3 -B code/row37.py --cache /path/to/cache`. One implementation
fixes six bits by the centering condition. The second joins two sets of
eighteen bits and uses a separate integer lower bound. Their different
outward allowances keep slightly different numbers of single rows.
Both final lists must match the same archived file byte for byte.

The same script checks the ten relevant examples from
[Table 5, version four](https://arxiv.org/pdf/0707.2173v4#page=23).
It tests all 684 moves of a single element for the discrepant entry,
then counts every difference after replacing 34 by 33 in its second
block. The catalogues are generated without using those examples.

## Lifting repeated 37-sign rows

`python3 -B code/row_assembly.py` verifies the six
[profiles and template lists](evidence/row-templates.txt) against
the three row catalogues. It checks the structure, coverage and
totals of the 72 intervals in [row-centered.json](evidence/row-centered.json)
and 545 in [row-shifted.json](evidence/row-shifted.json). A recorded
interval alone cannot certify failure at a lag.

For a full replay use `python3 -B code/row_assembly.py --cache PATH`.
This recomputes the profiles, the separate check of templates
lacking order-three symmetry, and both searches at constant centers.
The second constant-center program reports the first failed lag
for each of 125,331,072 labeled choices, grouped by interval and lag.
All failures occur by lag seven. Labels need not give distinct signs.

For the varying centers, the programs independently produce the
same 69,675 center records up to scaling. They then test
286,052,352 assignments of orientations. Both check the 84,850
surviving sign arrays, one by sign products and the other by support
intersections. The driver compares each interval to the archived
counts, with separate restart records per executable and input.
Add `--sample` to regenerate both center lists and test six intervals,
omitting the full constant-center search. Use the same cache to resume.

The [coverage proof](paper/row-assembly.tex) allows arbitrary locations
for the templates, including two mates in one word. It requires one
template pair per type and one center per template within a word.

## Recovering the signs of the 37 columns

Run `python3 -B code/column_products.py`. It verifies the local arithmetic
in the product theorem by direct powering and a real norm recurrence.
For one profile from the archived sign arrays it enumerates all
262,144 pairs of sign columns and obtains 262,143 images. The proof
for every profile uses the length-nine identities in the paper.
The [Lean collision theorem](lean/ColumnProducts.lean) applies directly
to `IsPair` through `Col.pair_collision`. Its conclusion allows only
the two opposite constant pairs as a nontrivial collision.

The script also reconstructs the eight sign arrays under
`evidence/witnesses/`. Each reconstruction fails the independent
lag test, as expected. Controls with two and three exceptional
columns give the same encoded data apart from the first moment.
The decoder checks the sums and energy conditions it uses. Test
every resulting sign array separately with `check_pair.py`.

## Affine dimension at length 333

The [article](span/paper.pdf) uses all sign pairs satisfying the
lag equations. Its [finite checks](span/anc/README.md) take no
data files. The [C++ grid calculation](span/anc/grid.cpp) enumerates
all trit grid projections, uses squared distances to group slots,
then restores every slot for direct cyclic products. The two
norm equations and rank test leave 72 choices over the rationals,
686 at five and eight at seven. The two mixed sums leave just
six relabelings of a rational triangle. The [Python
calculation](span/anc/check.py) uses a dual norm bound and plane
normals over the rationals, and matches Eisenstein products after
restoring unit and conjugate choices. It obtains the same triangle.
The article details the different counting conventions.
Both checks end with `OK`.

[Span.lean](lean/Span.lean) proves the distance sum 334 at every
nonzero shift of the columns and the final contradiction for
the triangle. Its slots use half-differences of signs, hence the
negatives of the bit differences. The last slot uses row -1
in place of 2, a cyclic rotation of one triple, which multiplies
the slot by a unit. Neither change affects the norm of a difference.
The exclusion of linear rank two and the two enumerations of
planar sets are outside Lean.

## Formal coverage and typesetting

The [Lean guide](lean/README.md) identifies the modules and qualifications.
The formal statement of the question is `Exists333`. The reported
[axioms](evidence/lean-axioms.txt) are for the stated supporting results.
The group classification covers arbitrary translations and the trivial
group. The integer criterion in [LagProbes](lean/LagProbes.lean)
works at every modulus $m\ge 56$. It assumes the congruences, the
error identities and the inequalities specified there. Its proof
checks the test words, the fourth moment argument and the final
elimination of a nonzero error. The analytic implication from Fourier
bounds and the sharper computational thresholds are separate.
The [sign triple theorem](lean/TripVariation.lean) starts from the
full integer lag equations at 333 and proves that at least one of
the sum and difference of the words varies on triples in all three
residue classes. It applies to any alignment satisfying those
equations. It does not assume the existence of a multiplier.
A [separate proof](lean/CrossSigns.lean) gives uniqueness up to common
translation from the ordered correlation products for lengths $2p-1$
with $p$ an odd prime. At 333 it assumes two actual pairs, equality
of one individual autocorrelation and equality of the full cross-correlation.
The modulus 97 test and scalar calculation of the
[companion article](cross/paper.pdf) are outside that formal statement.
The [two-mask parity proof](lean/AxisSigns.lean) assumes the full
`IsPair` equations and the three coordinate symmetries of `Axis.Shape`
on the disagreement mask and its binary inverse. It derives their
central columns, a congruence at all eight nonzero residues modulo
nine, and the difference of the two class totals modulo eight.
The individual bound and the major computational proofs remain
outside Lean.

For a PDF build, unpack the source bundle in its own directory, change
to the directory containing `paper.tex` and run the following three
times to finish the cross-references and table of contents.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

The bibliography is in the TeX sources. No shell commands are invoked
by the paper. The TeX build does not need the computations or Lean.

## Eight nonzero residues

The [template checker](code/eight_templates.py) expands
[23 representatives](evidence/eight-templates.txt) into 2,340 centered
pairs and tests the correlations modulo three. A line gives the
zero-based index, a number of initial free positions, then both words
encoded by adding one to the signed residue. The checker constructs
all replacements allowed by the energy, compares two orbit calculations
and tests that all 769 classes occur in the 62 products of lists.
It also counts the individual assignments by binomial coefficients.

The full template replay independently reconstructs the residue pairs.
[One program](code/eight_centers.cpp) sets both first moments to zero.
[Another](code/eight_anchors.cpp) fixes three positions and compares
signed distances. The case of sizes one and seven is checked by
the first program and separately by the unitary calculation in the
paper. The [weight-eight witness](evidence/eight-pair.json) solves
the margin equations. Run `python3 -B code/eight_pair.py` to check
all signed correlations and all projected directed difference counts
independently. The two sums are one and the two energies are 325.
This check makes no assertion of a lift to length 111 or 333.

## Five nonzero residues

The short checker in [residue_five.py](code/residue_five.py) verifies the support reduction, the 192 interval sizes and samples, including the integer Fourier bound. The data include SHA-256 digests of both mask lists in each interval and the two join reports. A full run with the selector above regenerates the two sets of lists, verifies the digests, compares the sorted masks without repetitions and checks both joins. The list files take about 2.5 GB during a full replay. The short checker does not regenerate them.

## Reflections of the disagreement set

The [short checker](code/disagreement_actions.py) derives three orbit
counts independently of the sign searches, checks the digest and interval
coverage of [the tables](evidence/disagreement-actions.json), and checks
the consistency of the remaining counts. The full selector reruns both
C++ programs on every block of 65,536 masks and compares their outputs
with the archive. The reflection hypothesis concerns the set of positions
where the two signs differ in a given alignment. Neither sign word is
assumed to have that reflection.

The eighth group uses 27 free bits and two central bits forced
by the order-three and order-nine evaluations. The two public
implementations gave identical counts for every one of the
2,048 new intervals. Of 5,334,832 sign assignments, 300,656 had
both sums one. Direct comparisons at the cyclic lags rejected all
of them. A [separate calculation](code/check_disagreement_four.py)
uses three field entries in the field of size 512 to reconstruct all
2,048 interval counts through the inversion step. It also solves the
sign systems directly in intervals 1965 and 2047, indexed from zero.

## Additional lag reflections

The [short checker](code/lag_reflections.py) reads the 11,113 projected
pairs, recovers the admissible labels at length nine and constructs a
graph in which each endpoint is a test of one sign word. It checks that
the selected endpoints and previously excluded cases cover all 206,786
edges. The stored counts give the expected outcomes of 168,199 new
tests. Checking these counts alone does not recompute the sign searches.

A full replay begins from the length-37 catalogue, finishes the opposite
lists before applying the repeated-total filter, compares both lists for
each of 15 groups, runs two projection joins and verifies each selected
sign test by both implementations. The phase count after linear
elimination is 40,149,132,469. No reflection of a sign word is assumed.

## Norms at the prime three

The script [norms_nine.py](code/norms_nine.py) multiplies the conjugates
of a word with nine formal coefficients. It checks the relative quadratic
norm formula, the cubic congruence modulo three, the norm congruence
modulo nine and the low binomial coefficients. The
[positive control](code/norms_nine_control.py) uses the polynomial
$1+X+Z$ and checks the support of the relevant ideals and all 36
cubic sums at active places. These are arithmetic controls. The local
arguments, reciprocity law and nonvanishing are proved in the manuscript.

## Two prescribed actions on one word

The [sign calculation](code/one_cases.py) assumes the additional
projection rows in [the input table](evidence/one-projections.json).
The first list comes from the four relevant parts of the lag tables.
The default check reconstructs the labels and counts the assignments
by multinomial sums. The full sign replay compares the trits and
their projection labels and checks the digests of the associated
norm coefficients. Different labels can give the same vector of
coefficients. The count of 762,109 measures labelled assignments
surviving a necessary test.

The [alignment check](code/one_affine.py) tests the case of an
invariant mixed ideal. It recovers the input systems from the stated
exceptions and checks the final relative orientations, including
translations of the margin. The full alignment replay also recovers
the four constant-residue pairs from the length-37 lists and rebuilds
the mixed solutions by elimination on the twelve noncentral slots.
The [moving-ideal calculation](code/one_screen.py) covers the remaining
case. The default check tests the 5,557 period certificates, 2,405
additional vectors, active residue comparisons and the two characters
on the 4,691 final entries. The full replay uses the length-37
catalogue and the first-side sieve of `--three-partner`. It recomputes
the mixed targets, residue symbols, orientation choices and comparisons
at the two places above three. In particular it evaluates both kinds
of primes congruent to 1 modulo 37 together, keeping the factor of
two at those congruent to 2 modulo 3. The preliminary flag for that
coordinate is ignored in mixed cases. Reopening 26,578 preliminary
negatives changed 62 intermediate records and left the final alternatives
unchanged. Use [the stage counts and hashes](evidence/one-moving.json)
to compare a fresh run.

## Divisors of the primitive norms

The initial tests in the section on primitive norms leave 228,960 assignments.
The default check validates the file identities, number of entries and
subtotals. Run `--one-divisors` for the arithmetic replay. The code
computes the three-conjugate product for each sign assignment and takes
a six-dimensional determinant. It proves primality with PARI/GP
`isprime` on the supplied bases and the remaining quotients. Use
`gp` on the search path or set `LP333_LIBPARI` to the path of a
local PARI shared library. Set `LP333_LIBGMP` if the library needs
an explicit GMP preload. The library option was tested with PARI 2.19.1.

The files `one-factors-f0.txt` through `one-factors-f5.txt` use the
six rows of the first list in the sign calculation. The files with
`m` in place of `f` use the corresponding rows of the second list.
In increasing order of the pair (projection index, trit code), a
minus sign indicates a nonpositive norm. An exclamation mark followed
by a prime records a single local contradiction. Otherwise each line
lists all factors in increasing order with one copy of the largest
omitted. A dot denotes the empty list. Checkpoints cover 500 labels
at a time with a possibly shorter last block. The [index](evidence/one-divisors.json)
records the hashes, label counts and four outcomes.

## Controls for the primitive ideal calculation

Run `python3 -B code/one_controls.py` from this directory. The
[controls](evidence/one-controls.json) select 89 of the labelled
assignments, including every one with a place of degree three
over the residual rational prime in the degree-eighteen field.
The checker reconstructs the signs and carries out the entire
three-factor multiplication as a cyclic convolution at length 333.
It checks every supplied prime on these examples by trial division
or a recursively verified element of order $p-1$. It then recomputes
the locations, the possible variations after the rank test and the
last test used on each control. The [extra vectors](evidence/one-vectors-high.json)
supply 22 more residue certificates. These individual checks do
not establish coverage of the 228,960 assignments.

## Closing the order-six case on one sign word

The [primitive calculation](code/one_primitive.py) continues with
each of the 228,960 labels that pass the divisor tests without an
immediate decision. The cubic equations force invariance on 209,672.
The remaining 19,288 require testing the differences of valuations
or treating an exceptional prime. The [ledger](evidence/one-primitive.json)
gives counts, the prime shapes by list, and hashes including projection
index, trit code, tests applied and prime shapes. The default verification
checks these totals and the selected controls. Use `--one-primitive`
to reconstruct the lists and verify the hashes. The replay includes
all sign phases from the prescribed inputs and uses PARI as above.
Run `--one-affine`, `--one-moving` and `--one-sign` for the
input generation and the independent comparison of sign lists.

This excludes a full sign solution with 260 and an order-three
multiplier on one word, even when the partner has no multiplier.
The Klein four group on one word with a trivial partner group
remains a possibility.

## Binary rank of a single word

For each sign word take the binary indicator of its negative support.
Add its shift through nine in characteristic two. The translates of
that sum must have dimension at least 72, even with a completely
unrestricted partner. The [proof](paper/binary-lines.tex) splits the
binary convolution along the 37-coordinate and explains how the
remaining field dimension one yields actual length-333 sign words.

Each [record](evidence/binary-lines.txt) begins with the method,
the order $h$, and a half-open range of exponents. For each order and
implementation the ranges form a partition starting at zero. No
exponent in the final range is least in its orbit. Both methods report
the sum of orbit sizes, the number of least exponents, a preliminary
bound on row sums, the count of sign masks after the initial tests,
the count through order nine, and the number surviving all tests.

- The [cyclic calculation](code/binary_lines.cpp) uses the tag
  `done`. It inserts the number of nonzero field elements covered
  after the orbit mass. It inserts two more counts after order nine,
  for the first one and first six nonzero 37-frequencies. Two
  checksums of the final list follow its size.
- The [field calculation](code/check_binary_lines.cpp) uses the tag
  `audit`. It omits the early absolute row bound of 21, which follows
  later from the sum and norm. It tests the order-nine bound with a
  different allowance for rounding. Both runs match on the initial
  mask counts and give empty final lists.

Run `python3 -B code/binary_lines.py` for the field arithmetic and
coverage checks on the records. This also constructs two complete sign
words from labels that pass the first six nonzero frequencies on the
37-coordinate. Computing the 333 autocorrelations directly shows
their first power failures in the next two frequency blocks.
Use `python3 -B code/replay.py --binary-lines`
to recompute all 32 intervals. The 16 intervals per method include
both orders. The two bit representations, orbit tests, joins of sign
choices and Fourier calculations are separate. Neither search assumes
a multiplier on the original signs.

## Full sign searches with graph multipliers

Run `python3 -B code/graph_lifts.py` to check the two new cases
in the manuscript subsection on two further graph searches. This includes the
projection stabilizer, the sign normalization, all 332 integer
correlations of each of the 180 surviving sign pairs, and two
independent proofs that the second Fourier spectrum exceeds the
required bound. One tests complex amplitudes and the other computes
a lower bound on the peak by transforming integer correlations.

Use `python3 -B code/replay.py --graph-lifts --cache PATH` to
regenerate the two complete searches independently. In
[graph-signs.json](evidence/graph-signs.json) the identifiers 83
and 85 select multiplication by 121 and 232 respectively. The latter
generates the same group as 211. Each interval entry gives the
identifier, graph parameter, half-open range in the first block,
number of words, number retained, two checksums of the retained
masks, modular hits, hits after the integer test at length nine
and full successes. Both executables enumerate every interval.
The first builds negative-support masks. The second expands sign
products at different lag representatives. Each recovers planted
phase assignments before testing the actual right sides. The
checksums are compared as diagnostics. The final agreement test
compares sorted lists of both complete words and the first failed
lag. The two specified ordered pairs of projections and the graph
actions are restrictions of the calculation.

## Searching all residual character-margin sign inputs

The [input generator](code/paley_inputs.py) reconstructs the remaining
projection lists. It cross-checks the nine-entry words for multiplication
by 10 using both the central signs and the normalized catalogue. It also
computes the list sizes by two products. For the graph actions it removes
the two projection choices already tested for both actions in
[twisted-lifts.json](evidence/twisted-lifts.json) and
[graph-signs.json](evidence/graph-signs.json). Only exchange and
translations by multiples of three on the coordinate modulo nine
are needed for that comparison.

```sh
python3 -B code/paley_inputs.py
python3 -B code/paley_search.py /tmp/lp333-character ten 290
python3 -B code/paley_search.py /tmp/lp333-character graphs 607
```

Each search command takes a cache directory, a mode and optionally
one or more zero-based indices. Omitting the indices runs that whole
mode. There are 3,843 first lists in `ten` and 3,758 rectangles in
`graphs`. The latter mode uses the generator 121 for the first half
of the rectangles and 232 for the second half. These searches are
substantial. The two sample indices only exercise the programs.

The [driver](code/paley_search.py) runs two separate implementations
and checks their records before committing a checkpoint. On restart
it compares the inputs, executable digests and saved data digest, and
checks the signs again. First-word lists for `ten` pass to their
respective partner solvers in memory. The two streams must have
the same digest. For `graphs` each rectangle records the dimensions,
visit and retention counts, two diagnostic checksums, and the sorted
list of all modular matches. The entries of a match are the two
base-three codes for the exceptional depths, followed by the first
failed lag and correlation. A lag of $-1$ with a value of zero records
a failed integer margin at nine. The checker rebuilds the sign words
and recovers the first word's position in its rectangle.

The [second lag checker](code/character_lags.py) forms the polynomial
of each **positive** support and its reversal. Multiplication modulo
$2^{16\cdot333}-1$ wraps the coefficients, in radix $2^{16}$, at
length 333. No coefficient can exceed $334$, so the digits read
the combined positive differences exactly. Four times each digit
minus $670$ is the corresponding combined sign correlation.
The checker processes every lag even for a failed integer margin.
Run `python3 -B code/character_lags.py` to compare it with direct sign
products on the eight stored pairs.

For multiplier 10 the [proof](paper/character-ten.tex) closes the
[remaining 3,843 lists](evidence/paley-ten.json). Each entry contains
the digest of the retained first words, the three block sizes, counts
before and after the Fourier test, then the primary and second partner
reports. The comparison of the two partner searches uses counts
by central signs. Individual identities come from the second solver.
The [multinomial check](code/paley_weight.py) recovers the labeled
counts on both sides of the nine-pair exclusion. Each `hit` in the
second solver's report gives the list, the partner profile
within that list, three first-word indices, the second sign word, then
a failed lag and value or two zeros for an incorrect integer margin.
Indices start at zero. Run the [record checker](code/paley_ten.py) with

```sh
python3 -B code/paley_ten.py --direct
```

It uses all nonzero lags at all 416 modular matches. Besides the two
support calculations, `--direct` also uses the defining integer products
on the signs. Of the 74 exact-margin matches, 52 first fail at lag 1,
18 at lag 2 and four at lag 3. Replaying the full generation of the
lists with `--paley-ten` takes substantially longer. These results do
not cover the graph actions or arbitrary margins.

## Recovering signs from a reflected disagreement set

Use [mask_lifts.py](code/mask_lifts.py) to check the [interval
records](evidence/mask-lifts.json) and the underlying orbit counts.
With a cache, the same program compiles both solvers and compares their
results with the records. The sample uses two nonempty intervals per
selected group. For the full computation keep the same cache and omit
`--sample`. Each newly checked interval is saved separately.

```sh
python3 -B code/mask_lifts.py
python3 -B code/mask_lifts.py --sample --cache PATH
python3 -B code/mask_lifts.py --group 7 --cache PATH
```

The table uses the numbering of the [sign calculation](paper/mask-lifts.tex).
Every row requires negation to preserve the set of disagreements after
centering its unique reflection. The generators in the second column fix
the set. The third column gives the size of the subgroup they generate
together with negation. The two words themselves can have trivial groups.

| `--group` | Further generators | Order | Mask classes | Balanced assignments |
|---:|---|---:|---:|---:|
| 0 | 260 and 10 | 12 | 192,992,923 | 3,142,633 |
| 1 | 260 and 121 | 12 | 28,917,076 | 424,152 |
| 2 | 260 and 232 | 12 | 28,917,076 | 422,784 |
| 3 | 10 and 112 | 18 | 44,029,440 | 2,523,193 |
| 4 | 260 and 112 | 12 | 7,500,276 | 266,184 |
| 5 | 10 | 6 | 495,700 | 5,928 |
| 6 | 121 | 6 | 473,200 | 3,903 |
| 7 | 232 | 6 | 473,200 | 4,122 |

Row 4 also requires multiplication by 31 modulo 37, with the
identity at nine, to exchange the disagreement mask and its
binary inverse. The first program tests all symmetric even binary
words of length 37 for the required inverse. The second enumerates
a cyclic group of order 513 by powers. They keep only triples with
full period 18. Shorter periods force a group already excluded
in the [earlier calculation](paper/disagreement-actions.tex).

Rows 5 through 7 require the indicated group to be the full
stabilizer of the mask. They also require multiplication by 260 to
exchange the mask with its inverse. Larger stabilizers in those cases
are dealt with by rows 0 through 3 and the earlier calculation.
One program generates the possibilities at orders 333 and 111 by
cyclic products of orbit indicators. The other uses Fourier inversion
and field traces.

For rows 0 through 3 the first program splits the binary words into
two factors, solves for inverses by elimination and tests affine
consistency by averaging over a subgroup of odd order. The second
uses sums on residue classes, inversion by powers, edge counts and a
decomposition over the field of four elements. Both recover signs
without imposing the averaging symmetry on those signs.

Each record gives the two endpoints of a half-open interval, the mask
count before and after the preliminary color-size tests, the number of consistent
systems, two mask checksums, the largest number of free bits and the
counts of normalized assignments and balanced pairs. The programs agree
on all 8,550 intervals. After counting the common intersection of the first
four rows only once, the search covers **303,736,083 distinct mask classes**.
The last column counts assignments per row, including repeats between
rows. None passes all the lag tests. The driver saves any proposed
solution and runs the independent integer check for all 333 shifts.

The [supplement](evidence/mask-runs.json) preserves the original
per-program streams without repeating the common columns. It supplies
their headers, interval order, all other fields (including the number
of hits), SHA-256 digests and the seven C++ sources used before
integration. Constant columns are stored once. The following check
reconstructs the exact stream bytes and verifies their hashes. The
optional second command exports them and the original sources to a
new directory. The binary hashes identify the historical builds.
Compilers on other machines need not reproduce those binaries.

```sh
python3 -B code/mask_receipts.py
python3 -B code/mask_receipts.py --extract historical
```

To test an exported source, compile it with a C++17 compiler and pass
the group number as its sole argument. Send the two interval endpoints
on standard input. For example, from the export directory, run

```sh
c++ -std=c++17 -O3 d18.cpp -o d18
printf '0 8\n' | ./d18 3
```

The initial catalogue line precedes the interval report. The original
paired runs cover every interval. The integrated programs were tested
on samples. A transcript check alone cannot validate the eliminations
or establish a negative result independently. For a full verification
from the integrated sources run both programs through the cache driver
without `--sample`.

The default replay also runs [a direct control](code/mask_control.py)
for row 3. This one mask has 16 normalized assignments, of which one
is fixed by the averaging subgroup and nine are balanced. The fixed
one is unbalanced. The script constructs the linear system by changing
one pair of opposite sites at a time and measuring the actual sums
and autocorrelations. It checks the nine balanced pairs with the
independent all-lag checker and verifies that every individual word
has trivial affine multiplier group.

In particular, a group of order greater than eight preserving the
unordered pair of inverse masks must be the full group of units modulo
nine times the two signs modulo 37. This surviving possibility and
the cases with no reflection are outside that eight-case exclusion.
The later interchange test below treats one of these possibilities.

## Positive controls for order-three lifts to 111

[The control program](code/circle_controls.py) restores the 25 pairs of
length-111 projections in the graph input. Each ordering of each pair
specifies a first row, a length-37 margin of a known partner and the
possible row totals at three. The two solvers must recover that partner.
These tests concern exact correlations of the projected rows.

From this problem directory run

```sh
d=$(mktemp -d)
c++ -std=c++17 -O3 code/circle_partner.cpp -o "$d/first"
c++ -std=c++17 -O3 code/check_circle_partner.cpp -o "$d/second"
python3 -B code/circle_controls.py "$d/first" "$d/second"
```

Both programs recover every specified partner. The full sorted lists
agree, with 100 ordered completions over 50 tests. The verifier checks
the alphabet, the order-three action, both margins and all 111
correlation sums on every returned pair. The [second
program](code/check_circle_partner.cpp) obtains its ternary coefficients
by direct cyclic products, extends tables one coordinate at a time,
recovers the central column by subtraction and checks integer lags
without the first program's finite-field character test. No sign lift
to 333 is inferred from these controls.

## One sign word from circle and line colorings

The [first-word generator](code/circle_trace.py) allows a separate
coloring of a line or a circle in the two trace coordinates for each
residue modulo three. The three positions outside the nontrivial
Frobenius orbits have free signs. A case already covered by the
all-line search is omitted. Only the first word has this restriction.
The two independent searches cover 335,919,404,424 further first
words in normalized cases. They agree on the 29,118 candidates.

The [arithmetic certificate](evidence/circle-cases.json) stores the
candidate masks, normalized scalar partners, factorizations,
obstructions and primality certificates. The [verification
program](code/circle_lifts.py) checks these data and constructs the
remaining 3,876 tests. Its first command checks the input digests
and sizes. The second checks the arithmetic. The third regenerates
the first-word lists and runs both partner programs as well.

```sh
python3 -B code/circle_trace.py
python3 -B code/circle_lifts.py
python3 -B code/circle_lifts.py --replay /path/to/new/local/cache
```

Use the same cache to resume. In the complete test, 6,469 first
words fail a sign or valuation test at conductor 111 and 20,468 have
no allowed margin at 37. For the other 2,181 the ideal tests force
an order-three action on the partner at 111. Of these tests, 1,120
use the ideal exponents alone. The additional tests in
[circle_ideals.py](code/circle_ideals.py) account for 997, 61 and
3 more. The two length-111 enumerations agree through the 4,237,439
assignments satisfying the row sums. None gives a partner. These
counts concern the indicated family of actual first words. They
do not cover all possible choices of the first word.

## Reflection exchanging the two inverse masks

The [interchange argument](paper/exchange.tex) tests the case
where multiplication by 112 fixes the disagreement mask and 260
takes it to its inverse. Both signs can have trivial multiplier
group. The scripts need C++17 with 64-bit integers and compiler
builtins as in the other mask tests. The first program has a portable fallback for bit reversal. Run from this problem directory.

```sh
python3 -B code/exchange_lifts.py
python3 -B code/exchange_lifts.py --cache /path/to/local/cache --sample
python3 -B code/exchange_lifts.py --cache /path/to/local/cache
```

The first command reconstructs the two streams of interval results,
checks their hashes and sizes, and verifies the totals. The sample
runs extra direct tests in both programs on intervals 0, 1, 37 and
7211. The last command runs all 7,287 intervals in both programs.
It resumes separately for each compiled program. An integer solution
would be saved and checked independently. Integrity checks on the
tables alone do not certify the search.

The two programs agreed on 1,908,888,800 classes. Of 584,839,644
assignments after the preliminary tests, 26,676,255 had both
sums one, and 3,263,031 also passed lag 111. None passed all lags.
The [table](evidence/exchange-lifts.json) and [supplement](evidence/exchange-runs.json)
give every interval, the two orders of execution and the four source
lines changed for compiler warnings. These preserve the original source
hashes. The case in which all twelve units fix the two masks individually
remains open.

A [balanced test input](evidence/exchange-example.json) at indices
$(1,24771)$ passes lag 111 and lags 1 through 6, then gives 14 at
lag 7. This pair fails **232** lags. The [independent check](code/exchange_check.py)
reconstructs the mask from these indices, calculates its inverse
and symmetry group by direct tests and computes all 333 lag sums.
The first command below verifies the control. The second is expected
to exit with status one because it tests for a genuine pair.

```sh
python3 -B code/exchange_check.py
python3 -B code/check_pair.py evidence/exchange-example.json
```

## Coefficient classes for binary quartics

The original conic exclusion uses 81 intervals, allowing every
constant term even under a nontrivial stabilizer. The
[refined count](paper/conics.tex) takes constant terms modulo
that stabilizer. The two counts have different multiplicities.
The additional programs check the exact coefficient classes and
drop the intermediate restriction at nine. Both allow arbitrary
signs at the roots, and neither imposes a form on the second word.

```sh
python3 -B code/circle_quadratics.py
python3 -B code/circle_quadratics.py --cache /path/to/local/cache --sample
python3 -B code/circle_quadratics.py --cache /path/to/local/cache
```

The first command recomputes the five root counts by marked
subsets and fixed points, and checks that the two lists of intervals
cover the coefficient representatives. The second runs the seven
short intervals with additional direct tests. The third runs the
full searches and compares each result to the
[record](evidence/circle-quadratics.json). The cache is separate
for the two executables, the cosine table and the sample flag.
A failed interval must pass in full before it enters the cache.
Checking the histograms alone leaves the spectral rejections to
the full replay.

After the two endpoints each record gives the number of coefficient
orbits, its partition by zero counts from zero to four, the number of
sum-one or sum-minus-one fillings, the number with admissible
three-class totals, and the number passing the spectral test. The
295 intervals for the first program and 292 for the second need only
agree in aggregate. The orderings, field generators and choices of
which coefficient to normalize differ.

## The remaining group of order twelve

For a reflected disagreement mask and its inverse both fixed by all
units modulo nine and both signs modulo 37, the
[separate parity tests](paper/symmetric-parity.tex) bound the number
of classes in the last order-twelve case by 15,337,528,490,470.
These are necessary tests. They do not construct signs or exclude the
group. The computations use one common first parameter, then count
compatible choices for the other two by grouping equal sets of residues.

```sh
python3 -B code/symmetric_parity.py
python3 -B code/symmetric_parity.py --cache /path/to/local/cache --sample
python3 -B code/symmetric_parity.py --cache /path/to/local/cache
```

Each [record](evidence/symmetric-parity.json) starts with two endpoints,
the subgroup size, the weighted number of triples, the weighted number
of pairs passing the separate test and the weighted number of triples
passing the joined test. The remaining four numbers are two checksums
per program. These depend on a choice of basis and are compared only
against the same program. The two programs agree on the integer counts
of every interval and subgroup. The first command checks the partition,
orbit sizes, and arithmetic of inclusion and exclusion. The second
recomputes five subgroup counts and three intervals in both programs.
The third runs all 7,321 cases per program, reusing completed intervals.
