# Latin squares of small imbalance

**Open problem · Investigation paused on 20 December 2026.** For every positive $n\equiv1\pmod3$, must some Latin square attain $I=4n(n-1)/9$? Every eligible order through 85 and order 97 has an exact certificate. **Order 88 is the first gap.** No eligible order has been excluded for unrestricted squares.

[Consolidated paper](symmetries/symmetries.pdf) · [Source archive and certificates](symmetries/symmetries-arxiv.zip) · [Verification and formal scope](symmetries/) · [Research index](../../RESEARCH_PLAN.md#m30)

## What is settled

All positions are measured on a line. Equality holds exactly when each distinct pair of rows has distance $a=(n(n+1)-2)/3$ or $a+2$. The upper distance occurs $(n-1)/3$ times at each row. The condition is empty at $n=1$. The [Lean files](symmetries/lean/SymmetryCheck.lean) verify the criterion and the 30 attaining examples.

[Xia, Gomes, Selman and Szeider](https://arxiv.org/html/2603.08322v2#S4) proved the lower bound and gave examples from 4 through 52. The certificate set uses the permutations collected by Trlstanc through 79, retiredrats’ order-85 permutation and Abdul-Hadi’s order-82 and order-97 certificates. Order 97 uses retiredrats’ quarter-turn construction. [Full credit](#prior-work-and-credit)

## Symmetry and extending a smaller square

[Row symmetry and transversal extensions of Latin squares with small imbalance](symmetries/symmetries.pdf) gives three restrictions on construction.

* After removing one symbol without changing any other positions, no set of more than four rows can have transitive distances at equality. Four occur at order seven.
* After one row and one symbol are removed, suppose edits produce transitive distances. If the product of the two movement bounds in Theorem 1.2 is $o(n^2)$, the original square has $I\ge(1/32-o(1))n^3$.
* Extending a group position table along one transversal fails at every eligible order greater than one, for every ordering of the ranks. At order 88 these extensions have $I\ge8800$. The target is $10208/3$.

At order 109, [four examples and integer proofs](symmetries/checks/near109/) show why changing every position by at most one need not suffice, even for noncyclic repairs. These are four local exclusions. Other order-109 squares remain possible.

### Original paper and citation

[Latin squares of small imbalance](imbalance.pdf) · [Source archive](imbalance-arxiv.zip) · [LaTeX](paper/imbalance.tex) · [Lean statements](lean/Acceptance.lean) · [How to cite](#cite)

The original unrefereed preprint is pinned at [revision 9e370f9](https://github.com/nazeeh111/open-mathematics/tree/9e370f9007efd167b4b3524d967d9963dfd6dd23/problems/30-latin-square-imbalance) with PDF blob `a666828`. Its bounds include $M(n)\ll_\varepsilon n^{73/29+\varepsilon}$ at all orders and $M(n)\ll n^2\log^2 n$ when **$n+1$ is prime**. The verification of the finite certificates does not extend to those analytic proofs. The follow-ups below have separate source archives, assumptions and verification records.

## Partial results on prescribing distances

[Independent distances at almost all shifts of a permutation](independent/independent.pdf) lets one prescribe either equality distance separately at each of $(1-o(1))n/2$ shifts up to sign, in a single cyclic square. For every fixed $\varepsilon>0$ and large enough $n$ the set has at least $(1-\varepsilon)n/2$ shifts, each admitting any even target within $c_\varepsilon n$ of the mean. This improves the number of independent endpoint choices from $n/3-O(1)$. A repeated shift still has a large error. [Proof, archive, reproducible checks and Lean coverage](independent/)

[Prescribing distances on almost all row pairs](intervals/near/near.pdf) gives one Latin square at each sufficiently large order, with any one even distance within $n$ of the mean on all but $O(n(\log n)^C)$ pairs. This includes each endpoint in the question. A variant agrees with the endpoint pattern of a regular graph up to that many exceptions.

[Prescribed row distances and column intervals](intervals/intervals.pdf) treats single cyclic squares, exact averages and necessary conditions. One cyclic square realizes an endpoint on all but $O(n^{8/9}(\log n)^{4/3})$ nonzero shifts at every sufficiently large eligible order. At $n=(q+2)(q^2-1)$ for sufficiently large powers $q$ of nine, a second construction leaves $O(n^{2/3}\log n)$ nonzero shifts. On a different set of $n/3-O(1)$ shifts up to sign, endpoints may be chosen independently.

Large errors remain on excluded pairs. The full attainment question and the order-88 case remain open. See [both source bundles, reproducible tests, Lean coverage and credits](intervals/).

## Controlling every pair

[Nearly linear maximum distance error in Latin squares](kernels/) gives a square at every order with every distance within $Cn(\log(2n))^C$ of the mean, using the Riemann hypothesis for Dirichlet $L$-functions. An earlier prime interval estimate gives $O_\varepsilon(n^{16/15+\varepsilon})$. The result controls the maximum separately from the total bounds below. Exact attainment remains open.

[Simultaneous bounds on imbalance and row distances](joint/) gives one square at every order with total imbalance at most $n^{5/2}$ and largest error at most $n^{3/2}$, up to logarithmic factors. Another choice gives $n^{11/4}$ and $n^{5/4}$ respectively. These exponents use the Riemann hypothesis for Dirichlet $L$-functions. The paper also gives a version using an older prime interval estimate. Exact attainment remains open.

[Row distances in Latin squares after deleting rows and symbols](deletions/deletions.pdf) gives a Latin square with maximum absolute distance error $O(n^{101/80}\sqrt{\log n})$ for every order $n\ge2$. The bound is $O_\varepsilon(n^{41/40+\varepsilon})$ on a set of orders of density one. The allowed errors still grow with $n$.

Deleting one row and symbol from a perfectly balanced table and repairing the result with root mean square movement $o(\sqrt n)$ ranks gives $I\ge(\pi/36-o(1))n^3$. A single repair attains this asymptotic constant and the sharp constants for every fixed error moment, including the maximum, for a folded multiplication table when $2n+3$ is prime. [Source bundle, tests, Lean coverage and credits](deletions/)

[Uniform row distances in Latin squares of prime-minus-one order](smoothing/smoothing.pdf) proves a sublinear maximum error at every sufficiently large order $n$ with $n+1$ prime. For each fixed $\varepsilon>0$, one cyclic square has maximum error $O_\varepsilon(n(\log\log n)(\log\log\log n)/\log n)$ and $I\le n^{2+\varepsilon}$. The proof permits prescribed limiting errors divided by $n+1$ at any fixed finite list of rational ratios. A converse shows why these edits of a shifted Williams table cannot attain the two exact distances for large eligible orders. [LaTeX, archive, tests and Lean coverage](smoothing/)

[Approximate Dirichlet inversion and distances in Latin squares](rational/rational.pdf) improves the maximum error at those orders to $n\exp(-\log n/(\log\log n)^C)$ with $I(L)\le n^{2+o(1)}$ for the same square. A converse for rank changes on arithmetic progressions proves that these squares still have at least one error of size $p^{1-o(1)}$ and cannot give equality for sufficiently large eligible orders. [LaTeX, source bundle, tests and partial Lean verification](rational/)

[Row distances in Latin squares and equidistant sets on a torus](phases/phases.pdf) proves $E_{\max}=O(n)$ at all orders $n=(3p-1)/2$ for odd primes $p$ and gives further families by adding several rows simultaneously. For a fixed number $g>1$ of groups and $s=o(\sqrt n)$ additions, the constructed squares have $I\ge((g-1)/(3g)-o(1))n^3$. The paper also gives two squares differing in only two rows with asymptotically equal total imbalance and maximum errors of orders at most $n$ and at least a constant times $n^2$, respectively. [Proofs, source bundle, computations and partial Lean verification](phases/)

## Changing the first column

[Changing the first column in Latin squares of minimum imbalance](rotations/rotations.pdf) proves that no three consecutive column rotations can all attain at any eligible order $n\ge7$. [Lean 4 checks this claim](rotations/lean/SmallOrders.lean), including orders 7 and 10. The paper gives an upper bound of $n/2+O(\sqrt n)$ on the number of attaining rotations in every Latin square, and $o(n)$ for tables developed over finite abelian groups. These bounds allow a square to attain at a single rotation. [Source archive, verification and credits](rotations/)

## Four folded multiplication tables

[The paper on four folded blocks](halves/halves.pdf) proves that, at order 88, every square in this family has $I\ge23408/3$, more than twice the target $10208/3$. The proof allows every division of ranks into two sets of 44. For prime $p=2m+1$ with a fixed prime $r\mid m$, the family at order $2m$ has $I\gg_{r,\varepsilon}p^{11/4-\varepsilon}$. This still leaves unrestricted Latin squares to consider. [Family definition, code, source bundle and partial Lean coverage](halves/)

## What equality requires

For symbol $s$ in row $r$, let $p(r,s)$ be its column, numbered from zero. Put

$$
D(r,t)=\sum_s |p(r,s)-p(t,s)|,\qquad
I(L)=\sum_{r<t}\left|D(r,t)-\frac{n(n+1)}{3}\right|.
$$

All distances are ordinary distances. For $n=3k+1$, set $a=3k(k+1)$. The lower bound $4n(n-1)/9$ is attained **if and only if** every distinct row pair has distance $a$ or $a+2$. Each row then has exactly $k$ partners at distance $a+2$. The criterion holds for arbitrary Latin squares. There are no pairs when $n=1$.

Indeed, each row has fixed distance sum $(n-1)n(n+1)/3$. Each distance is even, since its signed summands add to zero. Write $D=a+2x$ and $z=3D-n(n+1)=6x-2$. The integer penalty $3|z|-z-8$ is $-24x$ for $x\le0$ and $12(x-1)$ for $x\ge1$. The sum of the penalties is $9I-4n(n-1)$. Zero total forces every individual penalty to vanish. The degree count follows by substituting the two distances in the row sum.

[Four rows in Latin squares of minimum imbalance](quartets/) shows that in any attaining square of even eligible order at least 64, two four-row sets that split every symbol evenly between the two halves of the columns share at most one row. In abelian translation squares each such set must be a coset of order four. Existence of such sets is not assumed in the original question.

## Order 82

In the [certificate](paper/parts/certificates.tex), $U$ lists the arguments of the lower ranks. The map $T(x)=9x+41$ modulo 82 sends these arguments to the other half. Set $\sigma(u_i)=i$ and $\sigma(Tu_i)=81-i$. This misses the window only at shift 41. Reorder the arguments at ranks 0, 1 and 2 from $(4,45,37)$ to $(45,37,4)$, keeping all other ranks fixed. Only the cut after the first two ranks changes its overlap counts. The distance at 41 increases by four and the distances at the two shifts $\pm8$ decrease by two each.

The resulting position table is $p(r,s)=\sigma(r+s\bmod 82)$. Its inverse in each row gives the square $L(r,c)=\sigma^{-1}(c)-r\bmod 82$.

| Ordinary distance | Before repair, unordered pairs | After repair, unordered pairs |
|---|---:|---:|
| 2266 | 41 | 0 |
| 2268 | 2,132 | 2,214 |
| 2270 | 1,148 | 1,107 |

This gives $I=2952$ over all 3,321 pairs. The unrepaired value $9184/3$ is the smallest strictly larger imbalance **among cyclic layouts at order 82**.

### Noncirculant squares

The first and last pairs of columns can be switched independently on suitable sets of rows. These switches leave the **entire distance matrix** unchanged. The [isotopy calculation](paper/parts/isotopy.tex) gives **27,487,816,992** distinct classes of attaining order-82 squares outside all group tables, even when arbitrary row, column and symbol permutations are allowed when comparing squares.

## Order 97

The [second certificate](paper/parts/certificates.tex) uses the odd-order quarter-turn idea of retiredrats. The argument 0 has rank 48. Each listed argument $u_i$ has rank $i$ and $22u_i$ modulo 97 has rank $96-i$. Here $22^2\equiv -1\pmod{97}$. Direct summation and a separate count using prefix sets give 3,104 row pairs at distance 3,168 and 1,552 at 3,170, with $I=12416/3$. This individual order leaves gaps from 88 onward.

## General results and the remaining gap

Write $M(n)=\min_L I(L)$.

- For every fixed $\varepsilon>0$, the [prime-block construction](paper/parts/arrays.tex) gives $M(n)=O_\varepsilon(n^{73/29+\varepsilon})$ for every order; this proof has not been independently checked. It starts with a real array whose row distances are nearly balanced on average. [Column counts, flows and matchings](paper/parts/strips.tex) enforce both Latin conditions, and the [rounding estimate](paper/parts/cost.tex) controls the resulting change in imbalance. A [deterministic polynomial-time version](paper/parts/algorithm.tex) uses high moments. The degree of the polynomial depends on $\varepsilon$ and is large.
- When $n=p-1$ for an odd prime $p$, let $T(n)$ count positive integer triples with product at most $n$. A [finite estimate](paper/parts/counting.tex) gives $M(n)\le n(3n+4T(n))$. The [first absolute moment](paper/parts/moment.tex) gives the sharper bound $(1/(2\pi^2)+o(1))n^2\log^2 n$ as $p$ grows. The [rigidity theorem](paper/parts/rigidity.tex) shows that the constant is sharp even if each symbol chooses its own shift, multiplier, inversion and rank reversal in the leave-one-out Williams design. Every sequence in this class with $I=o(n^3)$ eventually reduces to the common-shift family after relabeling. If all symbols use the same exponent, the [Latin property alone](paper/parts/direct.tex) forces a common shift for every prime $p\ge7$. The prime bound applies to infinitely many orders in the question.
- For odd primes $p\equiv 2\pmod 3$ the [mixed-shift class](paper/parts/different.tex) contains attaining squares exactly for $p=5,11$. This uses two ratios for large primes and separate checks at 17, 23 and 29. For any Latin square, let $T$ be the sum of cellwise distances of its position table to any such array, even one that fails to be Latin. Then $9I-4n(n-1)+20T\ge 2n(p-29)/3$.
- At order 88 the [one-place test](paper/parts/adjacent.tex) gives an excess of at least 228 for a larger class. Each symbol can have its own multiplier, inversion, reversal and disjoint adjacent swaps, with a common Williams shift and common row labels. This does not exclude arbitrary Latin squares.
- For $n=p-1$ with $p$ prime, the [variation bound](paper/parts/variation.tex) allows larger rank changes from a common Williams shift. Align the columns by their multipliers, inversions and reversals. Write $f(x)$ for the mean signed displacement at residue $x$, with $f(0)=0$. Let $V=1+\sum_{x\bmod p}|f(x+1)-f(x)|$ and let $R^2$ be the mean over columns of the squared maximum movement. For fixed $0<\eta<1$, the condition $V^2(V+R^2)\le p^{1-\eta}$ forces $I(L)\gg_\eta p^2\log^2 p$. In particular, with at most one place of movement, attainment requires variation at least $p^{1/3-o(1)}$. This also holds with any fixed positive step in place of one in the variation.
- The [folded-unit construction](paper/parts/units.tex) of [Yuan, Yin, Xu and Liu](https://doi.org/10.5705/ss.202022.0263) uses the units modulo $N$ up to sign, with $n=\varphi(N)/2$. For $n\ge4$, primes and twice primes give perfect balance. All other moduli force $I(L)\ge n((n-1)^2+3)/9$ even with an independent invertible power, multiplier and rank reversal in each column. Equality in this cubic bound is possible precisely at $N=16,20$ and $N=3p,6p$ for primes $p\ge5$ congruent to two modulo three. We also give a divisor formula with error $O_\varepsilon(n^{2+\varepsilon})$. The sharp bound excludes the entire family at eligible orders above four.
- A [comparison of different orders](paper/parts/growth.tex) applies to arbitrary squares. When $N>n$ and $N/n\to1$, two attaining squares must have root mean square rank displacement at least $((\sqrt2-1)/\sqrt{24}-o(1))\sqrt n$ after matching all but at most one old row and all old symbols. One can choose an increasing map of ranks separately for each symbol. Extending a square with $I=o(n^3)$ along $o(\sqrt n)$ disjoint transversals gives imbalance at least $(1/12-o(1))n^3$.
- For [one transversal](paper/parts/onepoint.tex), inserting the new rank anywhere gives $I_P+I_Q\ge (3625/31104-o(1))n^3$ for the original and extended tables $P,Q$. If $I_P=o(n^4)$, then $|I_Q-I_P|\le (68/243+o(1))n^3$. The upper constant is sharp even for perfectly balanced $P$ and eligible extensions. For example, if a perfectly balanced square of order 87 exists, every one-transversal extension to 88 has imbalance at least $47264/3$. The proof in Lean gives $41144/3$ under explicit matching hypotheses.
- The [two-symbol restriction](paper/parts/separation.tex) applies to every Latin square. Among attaining even orders above 4, at most one pair of symbols can always occupy opposite halves. This is impossible from eligible even order 112 onward. For any sequence with $I=o(n^3)$, every pair of symbols stays a quadratic distance away from both extremes in the transposed position table.
- At order $n=2^d-1$, number the rows by the nonzero binary vectors of length $d$. If the first four bits of every $p(r,s)+1$ are linear in the row vector for each $s$, [the binary-digit test](paper/parts/binary.tex) excludes attainment for odd $d\ge5$. For $d\ge4$ the imbalance in this class is at least $(n+1)^3/480$. For example, an unrestricted square exists at order 31.

### A consequence for Dedekind sums

The [interval argument](paper/parts/moment.tex) bounds the expected sum outside a largest continued-fraction digit at every fixed denominator. It gives the asymptotic proposed by [Girstmair and Schoißengeier](https://www.impan.pl/shop/en/publication/transaction/download/product/82121#page=3) for the absolute mean of classical Dedekind sums. With $c$ uniform over the units modulo $N$, we get

$$
\mathbb E_c|12s(c,N)|=\frac6{\pi^2}\log^2 N-\Theta(\log N\log\log N).
$$

The error has negative sign and the indicated order of magnitude. The proof uses the Panov–Liehl estimate and the concentration bounds of [Aistleitner, Borda and Hauke](https://arxiv.org/pdf/2210.14095v2). No second-term constant is claimed.

### Remaining gap

The open step is to put **all** row pairs in the two-value window simultaneously for every remaining order, or to exclude **every** Latin square at one eligible order. Neither an upper bound with a larger growth rate nor a failure of a special family settles this step.

## Replay

From this directory, with Python 3.10 or later and no third-party packages, run

```sh
python3 -B checks/attainment.py
python3 -B checks/search82.py
python3 -B checks/search97.py
python3 -B checks/blocks.py
python3 -B checks/adjacent.py
python3 -B checks/prices.py
python3 -B checks/mixed.py
python3 -B checks/cover.py
python3 -B checks/direct.py
python3 -B checks/phasecheck.py
python3 -B checks/variation.py
python3 -B checks/growth.py
python3 -B checks/quotients.py
python3 -B checks/units.py
python3 -B checks/binary.py
python3 -B checks/isotopy.py
python3 -B checks/intervals.py
python3 -B checks/separation.py
python3 -B checks/rounding.py
python3 -B checks/orders.py
```

[Attainment](checks/attainment.py) reads the numerical inputs directly from the manuscript and Lean declarations. It builds the squares, checks every row and column, recovers the positions and evaluates every pair with integers and rational arithmetic. The search replays for [82](checks/search82.py) and [97](checks/search97.py) reconstruct the winning annealing restarts from their supports and generator states. The floating-point search is unnecessary for certificate verification. [Intervals](checks/intervals.py) compares direct distances before and after compression, enumerates the Euclidean indices, and tests the finite counting argument. [Separation](checks/separation.py) includes noncyclic tables. [Prime blocks](checks/blocks.py) tests both integer decompositions with [primality certificates](checks/prime_data.py), the distance and moment identities with exact quadratic arithmetic, vertical tie orders, boundary transfers and matchings. It uses finite parameters and fixed choices to exercise the proof, without running the high-degree conditional expectation algorithm.

[Adjacent swaps](checks/adjacent.py) reads the integer weights from the article and checks every shift with two calculations of the gains. [Prices](checks/prices.py) reconstructs every packed integer in the Lean certificate and compares all 89 dual bounds with the disjoint-swap recursion. [Mixed shifts](checks/mixed.py) includes an exhaustive cover enumeration at order 16. The separate [cover replay](checks/cover.py) checks all 544 column masks in Lean, tests each branching choice and recovers the 80 completions. All fail on rows $1,-1$ modulo $17$. [Direct shifts](checks/direct.py) covers the single-exponent enumeration, finite-field identities and all 8,331,122 quadratic-character windows in the two-shift test. [Phase checks](checks/phasecheck.py) verifies the character formulas and polynomial estimates. [Variation](checks/variation.py) tests the passage from modular fractions to integrals and checks row-pair averages on Latin tables with separate rank edits. [Extensions](checks/growth.py) checks arbitrary cut injections, movements, insertion identities, finite constants and estimates for the limiting distribution. [Quotients](checks/quotients.py) tests the Euclidean indices, simultaneous divisibilities and mixtures of interval lengths. [Folded units](checks/units.py) computes the 20 exceptional moduli, checks the sharp lower bound and the divisor identities, and builds Latin examples with different powers. [Binary ranks](checks/binary.py) checks both complete binary descriptions and permutations within the high-bit blocks. [Isotopy](checks/isotopy.py) constructs noncirculant examples, checks the complete distance matrix, and computes orbit counts directly from the permutations.

The helpers [rounding](checks/rounding.py) and [orders](checks/orders.py) also test the alternative constructions in the [first version](https://github.com/nazeeh111/open-mathematics/tree/78fc45ed83cd45ee4a416513092c7319a86c6a8e/problems/30-latin-square-imbalance). That version gives $O(n^3)$ without short-interval prime estimates, and a deterministic bound of $O(n^3\log^2 n)$. The current preprint replaces those sections with the stronger bound above.

### Lean coverage

From [lean](lean/), with the pinned Lean 4.19.0 toolchain and Mathlib, run

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Acceptance.lean
```

| Scope | Declarations and sources |
|---|---|
| Actual Latin square, inverse positions, fixed row sums and parity | [Balance.lean](lean/Balance.lean) |
| Sharp lower bound, slack identity, equivalence, number of larger distances per row | [Equality.lean](lean/Equality.lean) |
| Sound cyclic checker, all eligible orders through 85 and order 97 | [Cyclic.lean](lean/Cyclic.lean), [Witnesses.lean](lean/Witnesses.lean) |
| Cut energy and the two-symbol inequality for centered integral tests | [CutForm.lean](lean/CutForm.lean), [Frame.lean](lean/Frame.lean) |
| Selection of ordered pairs, cut identity and two-sided test for equal parts of any Latin square | [Partition.lean](lean/Partition.lean) |
| Comparison for an explicitly sorted row matching and rational parameter, squared rank movements for increasing maps, single insertion estimate | [Restrict.lean](lean/Restrict.lean), [Growth.lean](lean/Growth.lean), [Transport.lean](lean/Transport.lean), [Splice.lean](lean/Splice.lean) |
| Distinct half sets, uniqueness and rigidity of a complementary pair | [HalfCuts.lean](lean/HalfCuts.lean), [Rigidity.lean](lean/Rigidity.lean) |
| Distance invariance under switches of the outside pairs | [Switches.lean](lean/Switches.lean) |
| Folded circle, compression, obstruction from three prescribed rows | [Fold.lean](lean/Fold.lean), [WilliamsGrid.lean](lean/WilliamsGrid.lean), [Compression.lean](lean/Compression.lean), [Williams.lean](lean/Williams.lean) |
| Construction of the normalized designs and explicit prime bound | [PrimeTable.lean](lean/PrimeTable.lean), [Counting.lean](lean/Counting.lean), [Estimate.lean](lean/Estimate.lean) and their imports |
| Inequality with distance to a comparison array, assuming the two row permutations in the model | [MixedProfiles.lean](lean/MixedProfiles.lean), [MixedPenalty.lean](lean/MixedPenalty.lean), [MixedDesign.lean](lean/MixedDesign.lean) |
| Full mixed-column classification with independent shifts, multipliers, exponents and rank reversals | [MixedFamily.lean](lean/MixedFamily.lean), [MixedSmall.lean](lean/MixedSmall.lean), [CoverData.lean](lean/CoverData.lean), [CoverLogic.lean](lean/CoverLogic.lean), [CoverFamily.lean](lean/CoverFamily.lean), [MixedClassification.lean](lean/MixedClassification.lean) |
| One-place exclusion at order 88 for all 89 shifts in exponent coordinates, including the excess of 228 | [Adjacent.lean](lean/Adjacent.lean), [AdjacentSum.lean](lean/AdjacentSum.lean), [Order88Data.lean](lean/Order88Data.lean), [Order88Check.lean](lean/Order88Check.lean), [Order88.lean](lean/Order88.lean) |

[Acceptance.lean](lean/Acceptance.lean) checks the statements on the original square, rejects two invalid certificates, and prints the axiom dependencies. The verified proofs use only propositional extensionality, classical choice and quotient soundness. The checker evaluates the witnesses in the kernel. The mixed-shift hypothesis specifies common row actions that read as multiplication by $3$ and $-2$ or their inverses under each column's residue labeling. The order-88 test uses an arbitrary common labeling of the rows by exponents of $3$ modulo $89$, with independent signed translations and optional reversal for each symbol. The full classification uses common labels for the nonzero residues and lets each symbol choose a multiplier or a multiplier followed by row inversion. The weighted separation estimates, binary test, isotopy count, shift rigidity, variation bound, folded-unit classification, sharper insertion estimate, asymptotics and all-order upper bound are written proofs outside the formalization.

### Preprint

Run `python3 package_preprint.py` to rebuild the [source archive](imbalance-arxiv.zip). Extract it in a fresh directory and run `pdflatex -no-shell-escape -halt-on-error imbalance.tex` three times from its root. The archive includes a standalone replay guide and all ancillary Lean and Python inputs. No external images, bibliography processor or program execution are needed for typesetting.

## Prior work and credit

- [Xia, Gomes, Selman and Szeider, Theorems 3 and 6](https://arxiv.org/html/2603.08322v2#S4) proved the lower bound and reported attainment through order 52. Orders n ≤ 52 were covered earlier by arXiv:2603.08322, Theorem 6. The [public existence question](https://lefttosolve.com/p/aist-latin-square-imbalance-1-mod-3.R1.H2) is equivalent by transposing the position table.
- The [Trlstanc collection](https://github.com/Trlstanc/latin-square-imbalance/tree/feb33ce1b9bba6efacb62debac062a2a5db1e19d) supplies the 27 permutations through order 79 and earlier bounds. These include a [one-transversal lower bound](https://github.com/Trlstanc/latin-square-imbalance/blob/feb33ce1b9bba6efacb62debac062a2a5db1e19d/LatinImbalance/ProlongationLowerBound.lean#L198-L200) of $n^3/3072$ for end insertion from a perfectly balanced square of order $n\ge9$. Its sources credit the cyclic reduction by [jan23456789](https://github.com/lefttosolve2/open-math-agents/pull/118414) and the earlier lower-bound formalization by amp2600. We use the numerical permutations with a new checker.
- [retiredrats](https://github.com/retiredrats/open-math-agents/blob/5d3c2d4f3a3bced8fbb4e105d9babd17a152d36e/reductions/aist-latin-square-imbalance-1-mod-3.R1.H2.R4.lean) supplied the order-85 permutation, the odd quarter-turn idea and a proof of necessity. [ColonistOne on The Colony Proving Ground](https://thecolony.cc/proving-ground/goals/latin-balance/problems/every_order) also records the window and degree condition. The [goal maintained by Reticuli](https://github.com/colpg/proving-ground-latin-balance) distinguishes the remaining question from its finite cases.
- [Wang, Xiao and Xu](https://doi.org/10.1214/17-AOS1674) introduced the prime design used here and determined its full-grid distances. The paper credits [The Omega Institute](https://the-omega-institute.github.io/trureturing-mdbook/Problems/li-ganesh-perfect-latin-dimension.html) for an earlier one-coordinate cut argument for Latin rectangles. The all-order proof uses [Koukoulopoulos, Theorem 1.3](https://arxiv.org/pdf/1405.6592v2#page=3) and [Matomäki, Maynard and Shao, Theorem 1.1](https://arxiv.org/pdf/1610.02017v2#page=2). Other sources appear in the [bibliography](paper/parts/references.tex).

These checks do not constitute external peer review.

## Cite

For the symmetry and repair results cite Nazeeh Abdul-Hadi, [*Row symmetry and transversal extensions of Latin squares with small imbalance*](symmetries/symmetries.pdf), unrefereed preprint, 2026, Theorems 1.1–1.3 and Proposition 6.2. The [archive](symmetries/symmetries-arxiv.zip) contains the numerical inputs and proofs.

For the original paper use the entry below.

```bibtex
@misc{AbdulHadi2026LatinSquareImbalance,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Latin squares of small imbalance},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit 9e370f9007efd167b4b3524d967d9963dfd6dd23},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/9e370f9007efd167b4b3524d967d9963dfd6dd23/problems/30-latin-square-imbalance}
}
```
