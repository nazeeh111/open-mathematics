# Restricting rectangular multiplication to 4×4

We tested seven rational schemes for $\operatorname{tr}(ABC)$ with shapes
$4\times4$, $4\times p$, and $p\times4$. The aim was to embed square inputs
so that enough of the source products vanish or become proportional to leave
47. The [source fixtures](seeds/README.md) are identified individually and
their rectangular identities can be verified by exact expansion.

## Changing the common index

Put $B'=BL$ and $C'=RC$ with $L$ of shape $4\times p$ and $LR=I_4$.
Let $H$ be the kernel of $L$ and $K$ the kernel of $R^T$, both of dimension
$d=p-4$. The pairing between $H$ and $K$ is nondegenerate. Conversely any
two such subspaces with nondegenerate pairing yield a restriction: use row
and column bases of their orthogonal complements and invert the resulting
four-by-four product to normalize $LR$.

A term dies precisely when $H$ contains the row space of its right factor
or $K$ contains the column space of its trace-output factor. The
[optimizer](project.py) enumerates the spans of unions of these spaces up to
dimension $d$. Two partial spaces $E,F$ extend to admissible kernels exactly
when
$$
\operatorname{rank}(E F^T)\ge \dim E+\dim F-d
$$
in row-basis notation. Necessity follows by completing the pairing to an
invertible $d$-by-$d$ matrix. For sufficiency, add independent coordinate
vectors to $E$. If the required rank increases beyond the current one,
choose a coordinate whose pairing with $F$ increases the rank; the coordinate
functionals span $F^*$. When no rank increase is needed, any independent
coordinate works. Repeat with $F$ to obtain a full-rank pairing.

Every possible collection of killed slots generates partial spaces in the
enumeration. Maximizing the union count and constructing an admissible
completion thus gives an exact optimum for deletion alone.

| Source | Terms | Maximum deletions | Remaining |
|---|---:|---:|---:|
| AlphaEvolve notebook, 4×4×5 | 61 | 9 | 52 |
| Perminov c452, 4×4×5 | 61 | 9 | 52 |
| Perminov serendipitous base, 4×4×5 | 61 | 9 | 52 |
| Kauers–Moosbauer, 4×4×5 | 62 | 8 | 54 |
| Kauers–Wood, 4×4×6 | 73 | 19 | 54 |
| Stapleton, 4×4×6 | 73 | 19 | 54 |
| Perminov serendipitous base, 4×4×6 | 73 | 18 | 55 |

## Merging projected products

For $p=5$, the kernels are lines. Two right factors can become proportional
after projection only if their matrix pencil contains a matrix of rank at most
one with row space in the kernel. The same holds on transposing the trace-output
factors. The [pencil computation](pencil.py) partitions all rational kernel
directions by their exact patterns of zero and proportional factors.

For two initially nonproportional matrices $X,Y$, take the rational roots of
a nonzero quadratic minor of $X+tY$, and check every candidate by matrix
elimination. Include the rank-one direction of $Y$ separately. If all minors
vanish identically, a pencil of rank-one matrices either has a common row
direction or a common column direction. The possible row directions are
then a point or a projective line. The script enumerates these points,
all line intersections, one generic point per line and a point outside their
union. Patterns are constant on the resulting strata. Two strata admit a
nonorthogonal pair precisely when their linear spans pair nontrivially;
their generic parts are dense over the infinite field $\mathbb Q$.

Group the surviving terms by the projective classes of their two
projected factors. A group whose left forms are independent must contribute
one product after merging. Discounting every dependent group gives a
lower bound, and explicit restrictions attain it. The minima after merging
are still 52 for each 61-term seed and 54 for the 62-term seed. For the
AlphaEvolve notebook the apparent counts 46 and 47 arise from isolated
orthogonal kernel pairs $(e_1,e_2)$ and $(e_2,e_1)$, respectively.
Their induced inner-index product is singular, so neither computes
arbitrary square matrix multiplication.

## Reproduction

From this directory run, for example,

```sh
python3 seeds/verify.py
python3 project.py seeds/4x4x6-r73-stapleton.json --output projected.local.json
python3 ../verify.py projected.local.json --max-terms 73
python3 pencil.py seeds/4x4x5-r61.json --output merged.local.json
python3 ../verify.py merged.local.json --max-terms 61
```

The square outputs use ordinary row-major output coefficients. The square
verifier checks all 4,096 tensor entries. The rectangular source fixtures
use the transposed trace convention in the third mode.

## Allowing arbitrary linear embeddings when p = 5

For each of the four 4×4×5 schemes above the exact minimum after deletion
alone is **52 products**, even allowing arbitrary rational linear maps
$F:M_4\to M_{4,5}$ and $G:M_4\to M_{5,4}$ such that $F(B)G(C)=BC$
for all $B,C$. Here the first input $A$ of the trace tensor is fixed.
For the 62-term integral seed the extra freedom removes ten terms, improving
the 54-product index-only restriction to 52. The [square witness](embedding52.json) passes all 4,096 exact coefficient checks. [Kernels and eliminated slots](slack-results.txt)

To classify these maps, give the coefficient of $B_{ab}C_{cd}$ in
$(F(B)G(C))_{ij}$ row index $(i,a,b)$ and column index $(c,d,j)$.
This 64-by-64 coefficient matrix factors through dimension five. Its target
has rank four because its entries are $\delta_{ia}\delta_{bc}\delta_{dj}$.
If both coefficient matrices in the factorization had rank five, their
product would have rank five. Hence one has rank four. Transposing and
reversing the product exchanges the cases. If the first coefficient matrix
has rank four, its column space is the column space of the target, with
basis $(\delta_{ia}\delta_{bk})_{i,a,b}$ for $1\le k\le4$.
Thus $F(B)=BL$ with $L$ of full row rank. Taking $B=I$ gives
$L G(C)=C$, hence for any fixed right inverse $R$,
$$
G(C)=RC+hD(C), \qquad \ker L=\langle h\rangle,
$$
where $D$ is an arbitrary row-vector-valued linear function of $C$.

The terms killed by $F$ are determined by the line $h$. To kill further
selected terms with trace-output matrices $W_s$, the free correction must
solve $(h^T W_s)D=-\mathrm{vec}(R^T W_s)$, viewing $D$ as a matrix of
linear-form coefficients, with a consistent ordering on both sides.
This is possible exactly when evaluation $W\mapsto h^T W$ is injective
on the selected span: stacking $R^T$ and $h^T$ gives an invertible matrix.
A compatible span therefore has dimension at most four.

The [exact search](slack.py) bounds the occupancy of these small spans before
testing the rational ranks. Normalize each matrix to a primitive integer
vector, then reduce modulo three. Any feasible set spans at most four
dimensions there. Enumerate the reduced four-dimensional spans containing
at least five columns by collecting all zero relations supported on at most
five slots. Over this field every such relation splits into equal disjoint
signed sums of sizes at most two and three. Each extra column in the span
of any four independent columns has a relation with those four, so all
large occupancies appear. A dependent set of fewer than five columns can
be extended to a four-dimensional span of at least five columns by adding
independent columns from the fixture.

If no term vanishes in the fixed mode, the occupancy bound alone suffices.
Otherwise $h$ belongs to the finite list of lines spanned by rows of
rank-one fixed factors. For each such $h$, a basis of the surviving
evaluation vectors supplies an attainable starting count. Any improvement
uses a dependent set in the other factor list, so the enumerated spans
contain it. The program tests rational rank equality on the remaining
subsets and solves for $D$ exactly at the maximizing choice. Both
orientations are tested. Arbitrary rescalings of nonzero factors do not
affect the rank tests. Reproduce one result with

```sh
python3 slack.py seeds/4x4x5-r62-kauers-moosbauer.json --output slack.local.json
python3 ../verify.py slack.local.json --max-terms 52
```

These deletion counts precede any refactorization of the surviving sum. The
[pencil test](pencil.py) also treats proportional-pair merging for index-only
restrictions. [Full regrouping after arbitrary five-channel embeddings](regroup.md)
has exact minima of 52 for the three 61-term schemes and 51 for the 62-term
scheme. Bounded [two-sided](split6.md) and [one-sided](oneside6.md) six-channel
searches also produced exact 51-product witnesses.

## Searches after restriction

A bounded [rational flip search](walk.py) performed shared-factor
recompressions and tried shears chosen to make another factor proportional.
Starting from the first optimal deletion witnesses of the 61-term notebook
and the 73-term Kauers–Wood, rational serendipitous-base and Stapleton
schemes, the minimum term counts encountered were 52, 52, 53 and 51,
respectively, with a 400-state processing limit per seed. Every improved
scheme was checked exactly. Run `python3 walk.py projected.local.json --limit 400`
after generating the chosen witness with `project.py`.

The [numerical continuation](continue47.py) progressively removed terms
from these same four witnesses, with unrestricted real least-squares
updates after each removal. None of 32 starts reached an exact candidate.
The lowest rank-47 Frobenius residual was about 1.44304. To replay, run
`VECLIB_MAXIMUM_THREADS=1 python3 continue47.py projected.local.json`
for each of the four inputs. [Residuals](continued.txt)
