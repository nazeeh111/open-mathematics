# Length-333 Legendre pairs

**Open.** The results include two equivalent problems, necessary conditions
and counterexamples to the sufficiency of compression tests. There is no claimed Legendre pair of
length 333 and no unrestricted nonexistence proof.

[Multiplier descent and the limits of compression (PDF)](paper.pdf) ·
[TeX](paper/paper.tex) · [Source bundle](arxiv.tar.gz) · [Certificates](evidence/) ·
[Verification guide](verification.md) · [Lean scope](lean/README.md) ·
[Research index](../../RESEARCH_PLAN.md#m41)

The problem is to find two sign words of sum one whose combined cyclic
autocorrelation is $-2$ at each of the 332 nonzero lags. Equivalently,
the two negative supports each have size 166 and together represent each
nonzero directed difference 165 times. A solution would imply a Hadamard
matrix of order 668. The [other constructions at that order](https://hexagonmath.org/pdf/2611.00637v1#page=20)
leave this question open.

## An equivalent Hadamard problem

A real Hadamard matrix of order 668 has a signed automorphism of order
333 exactly when it is equivalent to the two-circulant construction
from a length-333 Legendre pair. In that case the cyclic subgroup of
order 333 is unique. The two cores in Table A2 of the
[order-668 construction](https://hexagonmath.org/pdf/2611.00637v1)
have no Hadamard completion admitting even an automorphism of order 37.
The result concerns those two sets of generators. It leaves open the
existence of another matrix with the required action.

[Companion article](automorphisms/paper.pdf) · [TeX](automorphisms/paper.tex) ·
[Source bundle](automorphisms/arxiv.tar.gz) · [Verification](automorphisms/anc/README.md)

## An equivalent short-vector problem

Take two integer words $x,y$ of length 333, each of sum zero. Their
combined squared norm must be 334. Require their combined cyclic
correlation to vanish modulo 167 at every shift and to be nonzero
over the integers at shift one. Require both first moments
$\sum_i i x_i,\sum_i i y_i$ to equal 167 modulo 333.

These conditions are necessary and sufficient. A determinant argument
forces the combined correlation to be $-167$ at shifts $1$ and $-1$
and zero at all other nonzero shifts. Taking cyclic antiderivatives
of sum 167 then recovers two binary indicators. The characterization
requires no multiplier, but the lattice search at length 333 remains
open.

[Short-vector article](roots/paper.pdf) · [TeX](roots/paper.tex) ·
[Source bundle](roots/arxiv.tar.gz) · [Small checks](roots/anc/check.py) ·
[Length-13 enumeration](roots/anc/roots13.py)

## When modular lag counts suffice

For arbitrary sign words of sum one, require each of the 332 directed
difference counts to equal 165 modulo $m$. **Every $m\ge 75$ suffices** for equality. With both
individual Fourier powers bounded by 668 at nonprincipal characters,
$m\ge 56$ suffices. There is also an equivalent integer test at each $m\ge 56$ using
a fourth moment and at most 19 linear tests in the lag errors.
These statements require no symmetry.

With the proper projections and the nonunit lags already correct,
the first two thresholds fall to 36 and 26, respectively. The latter
falls to 16 if the lag errors are also invariant under 10 or 73.
The article proves sharp thresholds for the corresponding integer
error problems. It leaves open which nonzero errors arise from signs.

[Modular tests](modular/paper.pdf) · [TeX](modular/paper.tex) ·
[Source bundle](modular/arxiv.tar.gz) · [Verification](modular/anc/README.md) ·
[Lean proof of the integer test](lean/LagProbes.lean)

## Variation inside sign triples

For **every alignment**, at least one of $a+b$ and $a-b$ must
vary on a triple $(i,i+111,i+222)$ in each class of $i$ modulo
three. A single choice of sign works across the three classes in
that alignment. This follows already from lag 111 and the combined
power at one primitive character. It needs no multiplier or
assumption on the two individual sums.

The [proof](triples/paper.tex) applies also at other lengths of
the form $9m$ under stated prime and order conditions. Two sign
examples at 333 have identical proper compressions and correct
lag 111 but different outcomes under this test. The examples
fail the full lag equations. The [program](triples/anc/check.py)
checks them and genuine Legendre pairs of lengths 45 and 117.
The [Lean theorem](lean/TripVariation.lean) proves the conclusion at
333 from the full sign equations. It leaves the other lengths and
the weaker Fourier assumption to the article.

[Sign triples article](triples/paper.pdf) · [TeX](triples/paper.tex) ·
[Source bundle](triples/arxiv.tar.gz) · [Verification](triples/anc/README.md)

## Affine dimension of the sign columns

At each residue modulo 37, form the six triples of step 111 from
the two words. Take the differences of the first and second bits
from the third in each triple, with bits equal to one on the
negative signs. This gives 37 columns of height 12. In every
alignment the differences from any fixed column have rank **at
least four over the rationals**, and **at least three over every
prime field of characteristic at least five**. No multiplier is
assumed. The statements give no corresponding modular bound at
two or three.

The [rational bound](rank/paper.pdf) uses a projective coincidence
test at 167. Two enumerations of the three-column frames agree on
the remaining 9,551 records. They lead to tests of reflections,
support sets, binary masks and integral signs. All 1,493 mask
triples at the last binary step fail to lift modulo four. For the
additional case with linear rank four and affine dimension three,
two enumerations of 353,193,844 ordered assignments leave eight
frames after the count equations. The final contradictions use
the lag equations.

[Projective orbits article](rank/paper.pdf) · [TeX](rank/paper.tex) ·
[Source bundle](rank/arxiv.tar.gz) · [Reproduction](rank/anc/README.md)

The [earlier proof for the bound of three](span/paper.tex) reduces the planar case to a triangle
with multiplicities 9, 10 and 18. One nonzero shift between the
first two labels supplies the contradiction. The [Lean
proof](lean/Span.lean) derives the distance identity and rules
out this last triangle. The linear rank argument and the finite
enumerations remain outside Lean.

[Affine dimension article](span/paper.pdf) · [TeX](span/paper.tex) ·
[Source bundle](span/arxiv.tar.gz) · [Two checks](span/anc/README.md)

## Recognizing both sign words from one cross-correlation

Let $K_s=\sum_i a_{i+s}b_i$. Among normalized length-333 Legendre
pairs, the residues of $(K_{s+9}-K_s)/4$ modulo 97 determine **both
full words**, up to common translation and the operation
$(a,b)\mapsto(b^*,a^*)$ of exchanging and reversing both words.
Every attained datum has exactly 666 ordered preimages. This statement
requires no symmetry. Which data can actually occur remains unknown.

The affine multiplier group of $K$, even when $K$ is read modulo 97,
equals the common multiplier group of the two words. The proof also
gives a complete invariant for the full trivial equivalence relation
when the two orientations are both used. It includes a separate
argument for lengths $2p-1$ with $p$ an odd prime if both individual
autocorrelations are supplied. The [Lean proof](lean/CrossSigns.lean)
covers that argument. At 333 it needs just one of the two
autocorrelations in addition to the full cross-correlation.

[Cross-correlation article](cross/paper.pdf) · [TeX](cross/paper.tex) ·
[Source bundle](cross/arxiv.tar.gz) · [Verification](cross/anc/README.md)

## Lifting pairs of complementary rows

The two sign words can be written as eighteen rows of length 37.
The [row catalogues](paper/row-catalogue.tex) contain all **680, 537 and 209**
classes of complementary row pairs with respective positive sums
$(1,1)$, $(5,11)$ and $(11,13)$. The [checks](code/row37.py) include
the examples in [Table 5 of Đoković's extended preprint](https://arxiv.org/pdf/0707.2173v4#page=23)
and identify a one-entry correction to its second $(37;18,18;17)$ example.

The [sign search](paper/row-assembly.tex) rules out a construction
using one repeated template pair per type of absolute sums.
Mates can occur in any positions, even in the same word. Negations
and reversals are independent. Copies of each template must have a
common center within each word. The two words may use different
centers. Tests on the **actual 666 signs** reject 125,331,072 labeled
assignments with constant centers and 84,850 with varying centers
after the preliminary equations. The counts include repeated arrays.
The argument allows both individual multiplier groups to be trivial.
It leaves open constructions with different templates or unrestricted
centers, and pairs without this row structure.

## What the results restrict

A unit $u$ is a multiplier of $a$ if $i\mapsto ui+c$ preserves $a$ for
some $c$. For a common multiplier the rows may use different translations.
Let $G_a,G_b$ denote the two groups. **Each has order at most four**
and every element has order at most three, with no hypothesis on the
other word. The [primitive ideal calculation](paper/one-primitive.tex)
excludes the remaining elements of order six. Equality at four would
require $\{1,73,260,332\}$ on one word and the trivial group on its partner. Even at length 111 one projected word
cannot have a multiplier of order four or nine. This latter statement
concerns individual elements. An order-four subgroup can instead have
three involutions.

If both groups are nontrivial, the only remaining unordered pairs are

| First group | Second group |
|---|---|
| $\langle73\rangle$ | $\langle73\rangle$ |
| $\langle73\rangle$ | $\langle260\rangle$ |
| $\langle10\rangle$ | $\langle10\rangle$ |
| $\langle121\rangle$ | $\langle121\rangle$ |
| $\langle211\rangle$ | $\langle211\rangle$ |

Nothing forces both groups to be nontrivial. In the second line the
**common** group is trivial. The proof excluding different order-three
actions checks the lifts of all 945 surviving projected pairs.

If the two signs share a multiplier of order three, the symmetries of
their autocorrelations are exactly the six units generated by that
multiplier and reversal. The [proof](paper/lag-reflections.tex) checks
11,113 projected pairs and 206,786 combinations of sign tests.

Another [test of actual sign words](paper/circle-lifts.tex) excludes
a separate circle or line coloring of two finite-field traces in
each class modulo three. There is no symmetry restriction on the
other word. Two independent programs cover 335,919,404,424 first
words beyond the all-line case, and an [arithmetic certificate](evidence/circle-cases.json)
reduces possible partners to 3,876 tests at length 111. None succeeds.

Several conclusions hold even when both groups are trivial.

- Given the length-nine row totals, one [cyclic product modulo 37](paper/column-products.tex)
  per pair of nine-sign columns recovers both words once a first
  moment is fixed. A permutation of the 37 columns that acts by
  an affine unitary map at each of the nine frequencies must
  preserve the signs themselves. The [decoder](code/column_products.py)
  includes checks on the ambiguous columns. The [Lean proof](lean/ColumnProducts.lean)
  derives uniqueness up to that exception from the sign equations.

- The squared Fourier magnitudes at primitive characters of orders
  333 and 111 have degrees at least **six** and **three** over
  the rationals. The [length-111 example](paper/sharp.tex) attains the
  second bound for the projected problem.
- Across both length-37 margins, either exactly two entries or at least
  eight are nonzero modulo three. At two there are
  [two possible classes](paper/ternary.tex). The
  [exclusion of five](paper/residue-five.tex) compares 18,020,625,810
  individual rows in six lists before the Fourier test. At eight the
  [template classification](paper/residue-eight.tex) reduces the search
  to 23 residue pairs and 769 classes after assigning the eight
  exceptional entries. The [explicit pair](evidence/eight-pair.json)
  attains eight in the length-37 equations. Neither word has a
  nontrivial multiplier. A lift to length 333 is unknown.

- Suppose the disagreement set admits a reflection in any alignment.
  Center it at the fixed point. The group preserving the disagreement
  mask and its binary inverse as an unordered pair has **order at
  most eight** with one possible exception, the full unit group
  modulo nine times the two signs modulo 37, of order twelve.
  Two [sign calculations](paper/mask-lifts.tex) agree on
  [8,550 intervals](evidence/mask-lifts.json) covering 303,736,083
  distinct mask classes. The conclusion requires no symmetry on
  either sign word. A [further sign search](paper/exchange.tex)
  rules out a reflection exchanging the two masks in the exceptional
  group. Both programs agree over [7,287 intervals](evidence/exchange-lifts.json)
  covering 1,908,888,800 more classes. Every unit in this group would
  have to fix both masks individually. The [example](evidence/exchange-example.json)
  passes lag 111 and lags 1 to 6, then fails at lag 7. The [earlier bound](paper/disagreement-actions.tex)
  on individual elements of the stabilizer is six.
  If all twelve units fix both masks individually, each sign word
  has sums on classes 1 and 2 modulo three differing by 4 modulo 8.
  This [Lean proof](lean/AxisSigns.lean) excludes the smaller
  order-three powers 64 and 256 under that hypothesis. The
  [combined parity tests](paper/symmetric-parity.tex) leave at most
  15,337,528,490,470 of the 500,394,224,531,964 possible mask classes.
  No assignment of signs satisfying all lags has been established.
- The Hamming distance in either orientation and every relative shift
  lies between **8 and 324**. The [proof of at least nine agreements](paper/seven.tex)
  works for every pair of four-letter projections at 111, bounding the
  one-norm of their sum below by 18. Neither Fourier coefficient vanishes
  at a nonprincipal character. A rational multiple of $\pi$ as the
  relative angle is possible only at order 37 with the two translated
  quadratic-character margins. The [sign search for multiplier 10](paper/character-ten.tex)
  excludes these margins with that common multiplier. Two programs
  handled all 3,843 remaining lists. All 74 matches with exact margins
  fail at least 174 lags among the representatives tested. This does
  not rule out multiplier 10 with other margins.
- The translates of the negative support of **each** sign word have
  [binary rank at least 72](paper/binary-lines.tex). This still holds
  after adding the shift by nine modulo two. Two independent
  enumerations tested 68,955,133 labels for full sign words after
  the initial restrictions.
- The two circulants have equal rank, either 297 or 333, over
  $\mathbb F_{167}$. The span of the binary disagreement word's
  translates is the whole even-weight space in at least 321 of
  the 333 relative shifts in each orientation.
- For **every** labeled compatible pair of odd length-nine projections,
  at least $2^{217}$ sign pairs with those projections and trivial
  individual groups pass all proper compressions and fail a unit lag.
  This count does not prescribe the nonunit lags.

## Projection results

The following are counts in different domains. The paper specifies the
equivalence relations and how each quotient lifts.

| Length | Assumption | Classes |
|---:|---|---:|
| 9 | Odd integers, sums one, projected correlations | 402,977 |
| 37 | At least one word has a multiplier of order four | 6 |
| 37 | Both words have order-three symmetry | 1,777,795 |
| 37 | Exactly one word has order-three symmetry | 60,439 |
| 37 | Both correlations have order-three symmetry, neither word does | 2,063 |
| 111 | Both rows have the order-six symmetry on the coordinate modulo 37 | 9 |

At length 37 the last three order-three rows sum to **1,840,297**. The
[one-sided](evidence/three-partner.json) and
[correlation](evidence/correlations.json) calculations include
independently checkable bounds on the number of partners. At length
111, when the correlation is invariant under multiplication by 10,
an affine action with this multiplier on a row reduced modulo three
also preserves its integer letters. The [lifting test](paper/transfer.tex)
does not require an action on the other word.

## Audit of prior exclusions

Summing each row on residue classes modulo $d\mid333$ preserves its
sum and the Fourier values at $d$th roots. Counting ordered index
pairs gives the projected combined autocorrelation $668\delta_0-666/d$.
The combined squared norms at lengths 3, 9, 37 and 111 are respectively
446, 594, 650 and 662. These implications go from full pairs to
projected pairs.

For translations, subtract the first moment $\sum_i i a_i$ from the
indices of the first word and similarly for the second. The moment
transforms by $m\mapsto um+c$ because the sum is one. Thus centering
is unique and makes every affine multiplier literal simultaneously.
Translations and reversals are independent. Unit decimation is common.
Exchange preserves the equation, and negation can first normalize a
row of sum minus one. None of these operations can impose a
nonidentity common multiplier.

[Ramos, Hulak and de Queiroz, v2](https://arxiv.org/abs/2607.20765v2)
exclude 21 of the 30 subgroups in the order-108 kernel, including all
19 of order at least nine. The [updated repository](https://github.com/Arthur742Ramos/hadamard-668-multiplier-obstructions/tree/691398b7634140269874a45024ed3041036cda9c)
and [Li](https://github.com/iwnlcern/lp333-fixed-multiplier-exclusions/tree/abc251bdf030605314fefbedeaadfd984bb4cd99)
cover IDs 2, 7, 9 and 10 as well. The [independent proof](paper/common.tex)
and [Lean theorem](lean/Common.lean) give the five possible common groups.
The [Left to Solve statement](https://lefttosolve.com/p/arxiv-2607.20765)
concerns reduction of a common multiplier modulo three. It alone would
still allow every subgroup in the kernel.

Two details of the reproduction matter.

- The [Table 2 counts](evidence/audit-values.txt) include all rows in the
  stated alphabet of sum $\pm1$ and energy at most 594. Enforcing
  complementary energy feasibility yields smaller counts at orders
  four and six. Testing the larger sets is safe and gives no matches.
- The release script stopped on a missing historical log. The separate
  reconstruction succeeded, and a [fresh DRAT run](evidence/drat.txt)
  verified all eleven original instances. The checker rejected a
  deliberately invalid proof for ID 13. See the
  [reproduction steps](verification.md#released-boolean-proofs).

## Sign searches with both graph actions

A [full sign search](paper/graph-lifts.tex) fixes one ordered set
of projections at nine and 111. It treats the common actions of
121 and 211 separately. Of 60,954,156,936 normalized first-word
choices over the two searches, 5,830,453 passed the first Fourier
test. Two partner solvers agree on [180 full pairs](evidence/graph-signs.json)
with these projections and the required congruences modulo 12.
Every pair fails the second Fourier test and at least 174 exact
lags. The conclusion is limited to these data and actions.

## Explicit tests that fall short

Each linked file is an ordered pair of full 333-entry sign arrays.
Both sums are one. Both multiplier groups in each row of this table are
exactly the group shown. Every example passes the equations at lengths
1, 3, 9, 37 and 111 and at all nonzero lags divisible by 3 or 37.

| ID in Table A1 | Individual group | Sign data | Failed lags out of 332 |
|---|---|---|---:|
| 0 | identity | [Trivial](evidence/witnesses/trivial.json) | 172 |
| 1 | generated by 73 | [Reflection](evidence/witnesses/id1-axes.json) | 160 |
| 3 | generated by 10 | [Order three](evidence/witnesses/id3-axes.json) | 186 |
| 4 | generated by 121 | [First graph](evidence/witnesses/id4.json) | 144 |
| 5 | generated by 211 | [Second graph](evidence/witnesses/id5.json) | 150 |

There is also a [pair with different order-three groups](evidence/witnesses/distinct.json)
whose intersection is trivial. The [lag ledger](evidence/lags.json)
gives every value, starting at zero. For example the trivial case
passes lag 1 but gives 14 at lag 2.

## Verify a proposed solution

From this directory run the following with Python 3.10 or newer.
The first command checks controls of both signs, sums, dimensions and lags.
The second deliberately fails with exit status 1 on the published example.

```sh
python3 -B code/check_pair.py --self-test
python3 -B code/check_pair.py evidence/witnesses/trivial.json
```

The [standalone checker](code/check_pair.py) accepts JSON with exactly two
integer sign arrays and returns status 0 for a valid pair. It prints the
two sums, all 333 integer correlations and the complete list of failed
lags. The separate [support checker](code/check_partial.py) verifies only
the weaker claims in the table.

## The exact gap

For a pair passing the proper projections and nonunit lags, put
$e(s)=(C_a(s)+C_b(s)+2)/4$ at a unit lag $s$. Choose one of $s,-s$
congruent to 1 modulo three. Its residues modulo 9 and 37 index a
$3\times36$ integer matrix with zero row and column sums. The first
two rows and first 35 columns determine the rest. Thus **70 more
integer checks on the same pair** suffice without any multiplier.
For the four nontrivial groups in the table of examples, 34, 22, 24
and 24 checks suffice respectively. These criteria are proved in
[Remaining.lean](lean/Remaining.lean) and [OrbitTests.lean](lean/OrbitTests.lean).

Zero is in the integer affine hull and the relative interior of the
convex hull of the error matrices in each of the five cases. For each
of the 19 profiles at nine under either graph action there are even
fixed projections at 9 and 111 for which every quadratic congruence on
the error coordinates valid throughout the exhibited family also holds
at zero. Neither hull establishes that a single sign pair realizes that zero. The simultaneous equations remain unresolved.

## Contributions and scope

Nazeeh Abdul-Hadi posed this investigation and specified the target,
prior-work audit, independent checks and formalization requirements.
OpenAI Codex developed the arguments, search programs, certificates,
Lean files and manuscript for this investigation. Separate fresh-context
Codex reviews checked selected arguments and computations. One supplied
the shorter alignment test using 1,331 rotations and integer
autocorrelation inequalities. Another review reconstructed all 2,048 counts
for the last disagreement action using a finite field of size 512 and
supplied the independent sign test on two intervals. These checks
are internal to the project. The companion articles were developed
in the same investigation. The short-vector review contributed the
length-21 examples showing why both additional conditions are needed
and the independent check at lengths 9, 13 and 21. The review of the individual binary
rank supplied two late failures now checked by direct products in
`binary_lines.py`. Separate reviews of the Hadamard article checked
the group argument and the arithmetic, including an independent check
of the norm equation. One observed that the inner products of core rows
already force the required border properties. A review of the graph
searches supplied a second spectral bound from the full correlations.
The modular review independently reconstructed the threshold examples
and counts. The column-product review contributed controls
with two and three ambiguous columns. The review of complementary
rows independently expanded the catalogues and checked the moment
identities, role counts and seven first-failure totals. The sign triples review found
the length-45 control pair, proposed a change on a constant triple
and gave the initial idea for a 333 example with the same sums
on triples. The paper uses two compensating changes to keep the
individual sums in the first example and all proper compressions
in the second. The review of the eight sign searches checked the
intersection of the first four families, gave the binary product
proof of the intersection parity and supplied a mask with nine
balanced lifts that averaging alone misses. The independent
[sign control](code/mask_control.py) checks all of these lifts.
The cross-correlation reviewer independently reproduced both
counts in the norm calculation, derived the quadratic lift at
427,423 and suggested the example that tests the cutoff at 97.
The linear rank review independently reconstructed the support and
frame counts in the named cases. It also led to a rejection test
for two simultaneously empty binary transcripts. Another review checked
all eight four-column frames from the original alphabet and derived
a further exclusion from a parity cut in the last distance table.
The [Lean calculation](lean/Four.lean) uses the separate
cross-correlation parity argument in the article. The interchange
review independently compared the variation equations with the sign
equations and motivated the lag-111 test input. The circle review
reconstructed both ideal counts and identified the need to distinguish
the Lucas certificates from the smaller prime tests. The review of
the order-twelve mask bound checked the subgroup counts at 7, 9 and
63 by a direct system in 54 variables. A separate review of the
agreement bound reproduced the affine count by Burnside's lemma and
all 11,510 binary preimage gaps by polynomial inversion. The review of
the multiplier 10 search supplied the check by labeled counts and
independently reconstructed the 416 terminal pairs.
The [references and acknowledgments](paper/references.tex) distinguish
prior mathematical results and searches, including the contributors to
the original multiplier exclusions.

The main PDF was compiled from the extracted 719-file archive. For a
local build, extract the archive into an empty directory and run
`pdflatex -halt-on-error paper.tex` there three times. The ancillary
files under `anc/` include the [verification guide](verification.md).
The proof of the individual group
bound uses mathematical arguments and finite computations beyond the
[formalized subset](lean/README.md).
