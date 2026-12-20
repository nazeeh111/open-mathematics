# Length-333 Legendre pairs

**Open.** The results here give necessary conditions and counterexamples to
the sufficiency of compression tests. There is no claimed Legendre pair of
length 333 and no unrestricted nonexistence proof.

[Manuscript source](paper/paper.tex) · [Certificates](evidence/) ·
[Verification guide](verification.md) · [Lean scope](lean/README.md) ·
[Research index](../../RESEARCH_PLAN.md#m41)

The problem is to find two sign words of sum one whose combined cyclic
autocorrelation is $-2$ at each of the 332 nonzero lags. Equivalently,
the two negative supports each have size 166 and together represent each
nonzero directed difference 165 times. A solution would imply a Hadamard
matrix of order 668. The [other constructions at that order](https://hexagonmath.org/pdf/2611.00637v1#page=20)
leave this question open.

## What the results restrict

A unit $u$ is a multiplier of $a$ if $i\mapsto ui+c$ preserves $a$ for
some $c$. For a common multiplier the rows may use different translations.
Let $G_a,G_b$ denote the two groups. **Each has order at most six**,
with no hypothesis on the other. Even at length 111 one projected word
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

Several conclusions hold even when both groups are trivial.

- The squared Fourier magnitudes at primitive characters of orders
  333 and 111 have degrees at least **six** and **three** over
  the rationals. The [length-111 example](paper/sharp.tex) attains the
  second bound for the projected problem.
- Across both length-37 margins, either exactly two entries or at least
  eight are nonzero modulo three. At two there are
  [two possible classes](paper/ternary.tex). The
  [exclusion of five](paper/residue-five.tex) compares 18,020,625,810
  individual rows in six lists before the Fourier test.

- The Hamming distance in either orientation and every relative shift
  lies between **8 and 326**. Neither Fourier coefficient vanishes
  at a nonprincipal character. A rational multiple of $\pi$ as the
  relative angle is possible only at order 37 with the two translated
  quadratic-character margins.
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
autocorrelation inequalities. These checks are internal to the project.
The [references and acknowledgments](paper/references.tex) distinguish
prior mathematical results and searches, including the contributors to
the original multiplier exclusions.

This research checkpoint includes the manuscript sources, proofs, code and data.
Integration and checks are continuing. The proof of the individual group
bound uses mathematical arguments and finite computations beyond the
[formalized subset](lean/README.md).
