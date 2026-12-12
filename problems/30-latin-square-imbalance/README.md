# Latin squares of small imbalance

**Open in general.** Every eligible order through 85 attains the bound. An order-82 square fills the gap in this range. A second new certificate gives order 97. The first order left by these certificates is 88.

[Preprint](imbalance.pdf) · [arXiv source bundle](imbalance-arxiv.zip) · [LaTeX](paper/imbalance.tex) · [Lean statements](lean/Acceptance.lean) · [Research index](../../RESEARCH_PLAN.md#m30)

## What equality requires

For symbol $s$ in row $r$, let $p(r,s)$ be its column, numbered from zero. Put

$$
D(r,t)=\sum_s |p(r,s)-p(t,s)|,\qquad
I(L)=\sum_{r<t}\left|D(r,t)-\frac{n(n+1)}{3}\right|.
$$

All distances are ordinary distances. For $n=3k+1$, set $a=3k(k+1)$. The lower bound $4n(n-1)/9$ is attained **if and only if** every distinct row pair has distance $a$ or $a+2$. Each row then has exactly $k$ partners at distance $a+2$. The criterion holds for arbitrary Latin squares. There are no pairs when $n=1$.

Indeed, each row has fixed distance sum $(n-1)n(n+1)/3$. Each distance is even, since its signed summands add to zero. Write $D=a+2x$ and $z=3D-n(n+1)=6x-2$. The integer penalty $3|z|-z-8$ is $-24x$ for $x\le0$ and $12(x-1)$ for $x\ge1$. The sum of the penalties is $9I-4n(n-1)$. Zero total forces every individual penalty to vanish. The degree count follows by substituting the two distances in the row sum.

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

- For every fixed $\varepsilon>0$, the [prime-block construction](paper/parts/arrays.tex) gives $M(n)=O_\varepsilon(n^{73/29+\varepsilon})$ for every order. It starts with a real array whose row distances are nearly balanced on average. [Column counts, flows and matchings](paper/parts/strips.tex) enforce both Latin conditions, and the [rounding estimate](paper/parts/cost.tex) controls the resulting change in imbalance. A [deterministic polynomial-time version](paper/parts/algorithm.tex) uses high moments. The degree of the polynomial depends on $\varepsilon$ and is large.
- When $n=p-1$ for an odd prime $p$, let $T(n)$ count positive integer triples with product at most $n$. A [finite estimate](paper/parts/counting.tex) gives $M(n)\le n(3n+4T(n))$. The [first absolute moment](paper/parts/moment.tex) gives the sharper bound $(1/(2\pi^2)+o(1))n^2\log^2 n$ as $p$ grows. The leading constant is sharp over all translations of the leave-one-out Williams design. This includes infinitely many orders in the question.
- The [two-ratio test](paper/parts/prime.tex) proves that this Williams family attains the bound at eligible odd primes exactly for $p=5,11$. For instance, the test excludes the family at $p=17$, although the certified order-16 square attains the bound.
- At order 88 the [one-place test](paper/parts/adjacent.tex) gives an excess of at least 228 for a larger class. Each symbol can have its own multiplier, inversion, reversal and disjoint adjacent swaps, with a common Williams shift and common row labels. This does not exclude arbitrary Latin squares.
- The [two-symbol restriction](paper/parts/separation.tex) applies to every Latin square. Among attaining even orders above 4, at most one pair of symbols can always occupy opposite halves. This is impossible from eligible even order 112 onward. For any sequence with $I=o(n^3)$, every pair of symbols stays a quadratic distance away from both extremes in the transposed position table.

The open step is to put **all** row pairs in the two-value window simultaneously for every remaining order, or to exclude **every** Latin square at one eligible order. Neither an upper bound with a larger growth rate nor a failure of a special family settles this step.

## Replay

From this directory, with Python 3.10 or later and no third-party packages, run

```sh
python3 -B checks/attainment.py
python3 -B checks/search82.py
python3 -B checks/search97.py
python3 -B checks/blocks.py
python3 -B checks/adjacent.py
python3 -B checks/isotopy.py
python3 -B checks/intervals.py
python3 -B checks/separation.py
python3 -B checks/rounding.py
python3 -B checks/orders.py
```

[Attainment](checks/attainment.py) reads the numerical inputs directly from the manuscript and Lean declarations. It builds the squares, checks every row and column, recovers the positions and evaluates every pair with integers and rational arithmetic. The search replays for [82](checks/search82.py) and [97](checks/search97.py) reconstruct the winning annealing restarts from their supports and generator states. The floating-point search is unnecessary for certificate verification. [Intervals](checks/intervals.py) compares direct distances before and after compression, enumerates the Euclidean indices, and tests the finite counting argument. [Separation](checks/separation.py) includes noncyclic tables. [Prime blocks](checks/blocks.py) tests both integer decompositions with [primality certificates](checks/prime_data.py), the distance and moment identities with exact quadratic arithmetic, vertical tie orders, boundary transfers and matchings. It uses finite parameters and fixed choices to exercise the proof, without running the high-degree conditional expectation algorithm.

[Adjacent swaps](checks/adjacent.py) reads the integer weights from the article and checks every shift with two calculations of the gains. [Isotopy](checks/isotopy.py) constructs noncirculant examples, checks the complete distance matrix, and computes orbit counts directly from the permutations.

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
| Distinct half sets, uniqueness and rigidity of a complementary pair | [HalfCuts.lean](lean/HalfCuts.lean), [Rigidity.lean](lean/Rigidity.lean) |
| Distance invariance under switches of the outside pairs | [Switches.lean](lean/Switches.lean) |
| Folded circle, compression, obstruction from three prescribed rows | [Fold.lean](lean/Fold.lean), [WilliamsGrid.lean](lean/WilliamsGrid.lean), [Compression.lean](lean/Compression.lean), [Williams.lean](lean/Williams.lean) |
| Construction of the normalized designs and explicit prime bound | [PrimeTable.lean](lean/PrimeTable.lean), [Counting.lean](lean/Counting.lean), [Estimate.lean](lean/Estimate.lean) and their imports |

[Acceptance.lean](lean/Acceptance.lean) checks the statements on the original square, rejects two invalid certificates, and prints the axiom dependencies. The verified proofs use only propositional extensionality, classical choice and quotient soundness. The checker evaluates the witnesses in the kernel. The weighted separation estimates, order-88 inequality, isotopy count, first-moment asymptotic and all-order upper bound are written proofs outside the formalization.

### Preprint

Run `python3 package_preprint.py` to rebuild the [source archive](imbalance-arxiv.zip). Extract it in a fresh directory and run `pdflatex -no-shell-escape -halt-on-error imbalance.tex` three times from its root. The archive includes a standalone replay guide and all ancillary Lean and Python inputs. No external images, bibliography processor or program execution are needed for typesetting.

## Prior work and credit

- [Xia, Gomes, Selman and Szeider, Theorems 3 and 6](https://arxiv.org/html/2603.08322v2#S4) proved the lower bound and reported attainment through order 52. The [public existence question](https://lefttosolve.com/p/aist-latin-square-imbalance-1-mod-3.R1.H2) is equivalent by transposing the position table.
- The [Trlstanc collection](https://github.com/Trlstanc/latin-square-imbalance/tree/feb33ce1b9bba6efacb62debac062a2a5db1e19d) supplies the 27 permutations through order 79 and earlier bounds. Its sources credit the cyclic reduction by [jan23456789](https://github.com/lefttosolve2/open-math-agents/pull/118414) and the earlier lower-bound formalization by amp2600. We use the numerical permutations with a new checker.
- [retiredrats](https://github.com/retiredrats/open-math-agents/blob/5d3c2d4f3a3bced8fbb4e105d9babd17a152d36e/reductions/aist-latin-square-imbalance-1-mod-3.R1.H2.R4.lean) supplied the order-85 permutation, the odd quarter-turn idea and a proof of necessity. [ColonistOne on The Colony Proving Ground](https://thecolony.cc/proving-ground/goals/latin-balance/problems/every_order) also records the window and degree condition. The [goal maintained by Reticuli](https://github.com/colpg/proving-ground-latin-balance) distinguishes the remaining question from its finite cases.
- [Wang, Xiao and Xu](https://doi.org/10.1214/17-AOS1674) introduced the prime design used here and determined its full-grid distances. The paper credits [The Omega Institute](https://the-omega-institute.github.io/trureturing-mdbook/Problems/li-ganesh-perfect-latin-dimension.html) for an earlier one-coordinate cut argument for Latin rectangles. The all-order proof uses [Koukoulopoulos, Theorem 1.3](https://arxiv.org/pdf/1405.6592v2#page=3) and [Matomäki, Maynard and Shao, Theorem 1.1](https://arxiv.org/pdf/1610.02017v2#page=2). Other sources appear in the [bibliography](paper/parts/references.tex).

Nazeeh Abdul-Hadi selected the question and research goals. OpenAI Codex developed the new proofs, search, formalization and manuscript. Separate Codex sessions reviewed the mathematical steps. These checks do not constitute external peer review.
