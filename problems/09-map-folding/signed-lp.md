# A signed linear relaxation of three-row folding

Use the physical MV input and the [layer-order characterization](README.md#the-layer-order-model). For distinct cells let $x_{ab}$ represent the indicator that $a$ lies below $b$. Use one variable per unordered pair by substituting $x_{ba}=1-x_{ab}$. Impose the following rational linear constraints.

1. $0\le x_{ab}\le1$, and $x_{ab}=1$ for each prescribed directed hinge $a\to b$.
2. $1\le x_{ab}+x_{bc}+x_{ca}\le 2$ on each triple of distinct cells.
3. For each two directed hinges $(a,b),(c,d)$ on the same page impose
   $$x_{ac}-x_{bc}-x_{ad}+x_{bd}=0.$$

There are $O(n^2)$ variables and $O(n^3)$ constraints of bounded coefficient size, so rational feasibility is a polynomial-time necessary test. For a zero-one solution the triangle bounds exclude directed triangles and hence make the comparison tournament a total order. In such an order $x_{ac}-x_{bc}$ is the indicator that $c$ is strictly inside the interval from $a$ to $b$. Its equality with the corresponding indicator for $d$ is precisely nonalternation. Thus zero-one feasibility is equivalent to folding.

## What the relaxation detects

On the four endpoints of a single pair of directed same-page hinges the relaxation describes the exact convex hull of the orders $abcd,cdab,acdb,cabd$. In that order the mixture coefficients are
$$
x_{bc},\quad 1-x_{ad},\quad x_{ac}-x_{bc},\quad x_{bd}-x_{bc}.
$$
Bounds and triangles give nonnegativity. The signed equation makes their sum one, and direct substitution recovers all four cross comparisons. Conversely each listed order satisfies the constraints. This also proves that four-endpoint propagation is sound on fractional solutions. Any comparison already fixed to zero or one discards all local vertices violating it from the support. Transitivity of fixed comparisons follows from the triangle bounds. Induction on the additions in the [closure algorithm](closure.py) proves the assertion.

The [width-six](obstruction.py) and width-eight label strings in the [certificate file](signed_lp_exclusions.json) both survive that closure. The LP rejects both. The checker regenerates the inequalities from each input, multiplies them by the certified nonnegative rationals, and obtains $0\le-1$. The two certificates use 51 and 78 inequalities, respectively. A third certificate uses 219 inequalities to exclude the [width-thirteen example](split-closure.md) that survives testing both directions of every unresolved comparison and retaining common consequences to a fixed point. For this last certificate, SciPy/HiGHS solved the nonnegative dual system $y^T A=0$, $y^T b=-1$. Rational reconstruction gave the stored multipliers, all checked exactly by the same verifier.

## A locally valid no-instance with a half-integral solution

The fully labeled $3\times16$ grid below admits a feasible solution with all comparisons in $\{0,1/2,1\}$, yet has no flat folding. Thus even half-integral feasibility of this signed relaxation gives false positives for the unrestricted decision problem.

~~~text
11011111011110000010101001010110010000010100010100000101010100101100100110000
~~~

The [certificate](signed_gap.json) supplies every comparison of the 48 cells. The verifier reconstructs all 77 labeled hinges, checks Maekawa parity at every interior vertex, then checks the box, hinge, triangle and signed-pair constraints with exact arithmetic. To exclude a fold it encodes a strict total order by a Boolean comparison for each unordered pair. The clauses prohibit directed triangles, impose the labeled hinge directions and exclude both alternating orders for each same-page pair. These are precisely the layer-order conditions. The resulting 36,121-clause formula has an LRAT refutation, regenerated and replayed by the independent Lean checker with the commands below. This replay uses the Python formula construction. An independent [Lean generator](lean/OrderCNF.lean) starts from the physical MV assignment, and a theorem proves that every `ValidStack` satisfies its generated formula. Direct LRAT replay on the Lean-generated formula also excludes a stack.

In the physical construction the upper two rows encode Morgan's word `SNSSNENSSNNWNNN`, and the bottom row is boundary padding. This example rules out the signed LP alone even on inputs with a uniform seam. Its upper strip is itself unfoldable. A second example survives that additional test, even with agreement on the middle order.

## A thirteen-column gap with compatible strip folds

~~~text
01010001111000001010100111000001010001010010110100011001011000
~~~

This locally valid input has a half-integral LP witness with 333 half entries among its 741 pair comparisons. The upper and lower two-row strips also have actual folds. Both witness orders place the middle-row columns in the order $0,1,4,5,6,3,2,12,9,10,11,8,7$. Nevertheless the full three-row grid has no fold. The [certificate](signed_strip_gap.json) contains the fractional comparisons, both strip orders and an LRAT refutation for the 19,264-clause full-grid order formula. The [replay program](signed_strip_gap.py) checks them independently. Thus requiring an LP solution and a compatible pair of independently folded strips is insufficient. The test asks for separate witnesses for the LP and the compatible strips. Lean checks the [positive certificates](lean/SignedGapWitness.lean) on the actual 62-label assignment and proves [nonexistence of any full valid stack](lean/SignedGapNoFold.lean) for the same assignment. The latter proof uses kernel reduction of a compact unit-propagation refutation; acceptance of external solver output is unnecessary for this ground theorem.

One further strengthening *does* exclude this thirteen-column grid. Require the LP point to belong to the convex hull of actual total-order comparison vectors. By the four-endpoint argument above, the signed LP fixes every comparison in the propagation closure. If such a point were a mixture of total orders, every order of positive weight would extend that closure. For each same-page pair $p$, write $S_p$ for its signed crossing expression. The certificate includes integer weights $w_p$ with
$$\sum_p w_p S_p\ \ge\ 1$$
on every total order extending the closure. Its left side would have expectation zero under the LP equations. The verifier proves the inequality by dynamic programming over all 9,483 downward-closed prefix sets. From a prefix, it tries each next cell $v$ whose predecessors have appeared. This adds exactly those terms $x_{uv}$ with $u$ already in the prefix. The minimum at the empty prefix is one. For the sixteen-column example, an analogous certificate uses only the top two rows after restricting the propagated comparisons: the minimum is four over 12,189 prefix sets. Thus the total-order-hull strengthening excludes both examples. A different [fourteen-column counterexample](balanced-cancellation.md) disproves completeness on general grids. Optimizing arbitrary signed sums over topological orders is already NP-hard, and the polytope of all signed crossing vectors can have extension complexity exponential in the physical width. [Reduction and projection proof](signed-pricing.md)

Starting with either example, the failure persists at every larger width. Keep the old grid and append a copy of its last column. For comparisons between cells with different original parents use the old fractional value. Give each new cell an integral comparison with its parent, alternating the direction by row. Each duplicated transverse hinge respects the old comparison. On the transverse page the two copies of that hinge satisfy the signed equation because their two parent-to-copy comparisons sum to one. Hinge pairs with distinct parent hinges inherit the old equation; each new longitudinal hinge has both endpoints projecting to one parent. No old hinge incident there occupies the new longitudinal page. The signed equations on that page therefore cancel in pairs. A triangle involving both a parent and its copy satisfies the bounds because their comparisons with a third cell are identical. Each new unit square has a valid local order obtained by replacing the two end cells of its old transverse hinge with an oppositely ordered pair of copies; the four physical labels satisfy Maekawa. Restriction to the old columns still excludes a fold. The same expansion of a boundary cell into adjacent parent and copy layers extends the two strip witnesses and preserves agreement on the middle row. Iteration gives a half-integral counterexample with compatible strips at every width at least thirteen.

For a supplied half-integral point in the convex hull of folds, reflection produces a decomposition into two genuine folds. In the absence of any triangle of half comparisons, membership of a proposed point can be tested by parity propagation. [Proof and verifier](half-hull.md)

## A seven-column obstruction to integrality

Take the following full physical label string in repository order.

~~~text
00101000001001101011111011011001
~~~

The transverse triple orders alternate $A<B<C$ and $C<B<A$, starting with the first. All three rows have longitudinal directions $++--++$, where a plus points toward increasing column. In **every** full fold,
$$x_{A_0 A_5}=x_{A_0 A_6}.$$
Indeed, let $t_i$ be the rank of $A_i$ and suppose $t_5<t_0<t_6$. Comparing the even-page hinges at boundaries 2 and 4 forces $t_5<t_3$. The odd-page hinges at 3 and 5 now force $t_6<t_3$. The odd-page hinges at 1 and 3 force $t_3<t_1$. Hence $t_0<t_3<t_1<t_2$, so boundaries 0 and 2 cross on the even page. This is impossible. Since $t_5<t_6$, the displayed equality follows. For example, the column order $0,1,4,3,2,5,6$, with each column expanded into its prescribed triple, is a full fold.

Here is a fractional solution. In increasing order of the first column $i$, row $i$ of the table gives $2x_{ij}$ for $j=i+1,\ldots,6$. Between distinct columns use these values for every pair of physical rows. Within a column give each pair its prescribed comparison value.

~~~text
2 2 1 1 1 2
  2 1 1 1 1
    0 0 1 1
      0 1 1
        2 2
          2
~~~

The [exact verifier](signed_hull.py) checks the full three-row LP on these entries. They give $x_{A_0 A_5}=1/2$ and $x_{A_0 A_6}=1$. The equality valid on every fold also holds on their entire convex hull, which therefore excludes this point. In particular the bounded LP has a fractional vertex on a fully prescribed input. This seven-column example has integral solutions. The separate sixteen-column example above shows that even the existence of an integral solution can fail.

## Size required by an exact formulation of all pair comparisons

For a fixed MV input $I$, let $P(I)$ be the convex hull of the zero-one comparison vectors of all its valid folds. An extended formulation may introduce arbitrarily many auxiliary real variables; its size is the number of inequalities in a polyhedron projecting onto $P(I)$. On a family of foldable three-row inputs of width $n$, every such formulation needs $2^{\Omega(\sqrt n)}$ inequalities.

Indeed, take the [fixed grid realizing every marked order](universal-order.md) with $2k$ marked middle-row cells and $n=16k^2-3$. Project $P(I)$ to comparisons between pairs of these marks. Every valid fold induces a permutation, and every permutation occurs on this one input. Linear projection commutes with taking a convex hull, so the image is exactly the linear ordering polytope $\mathrm{LOP}(2k)$. Maksimenko proved that a face of this polytope is affinely equivalent to the correlation polytope of order $k$. Kaibel and Weltge proved that its extension complexity is at least $(3/2)^k$. Any extension of $P(I)$ also extends its projection, and restricting an extension to the preimage of a face adds only an affine equality. Thus $\operatorname{xc}(P(I))\ge(3/2)^k$. [Maksimenko, 2017](https://arxiv.org/abs/1704.06170) · [Kaibel and Weltge, 2015](https://arxiv.org/abs/1307.3543)

Using only three target lanes yields the sharper tight worst-case bound $2^{\Theta(n)}$. [Linear-width correlation face](fold-correlation.md) This lower bound concerns exact representations of all pair comparisons. All the constructed grids are foldable. A recognition algorithm can return a yes/no answer without representing their fold polytopes. The thirteen- and sixteen-column examples above disprove the proposed signed-LP decision test.

## Reproduction and verification scope

From this folder, the certificate and arithmetic checks require Python alone. The LRAT replay uses CaDiCaL and the checker built from [CheckGuardLRAT.lean](lean/CheckGuardLRAT.lean). The final command uses the Python package `z3-solver` to repeat the rational and bounded-denominator feasibility queries.

~~~sh
python3 signed_gap.py
python3 signed_gap.py --check --solver /path/to/cadical --lrat-checker /path/to/check-guard-lrat
python3 signed_strip_gap.py --lrat-checker /path/to/check-guard-lrat
python3 signed_hull.py
python3 signed_lp.py --verify-exclusions
python3 signed_lp.py --check
~~~

The [Lean 4 proofs](lean/SignedHinges.lean) establish the signed criterion for two hinges, the four-order decomposition at any common denominator and the equality of the two comparisons for every eligible sequence of seven distinct ranks. The seven-column fractional point and the Farkas sums are also checked by exact Python arithmetic. For the thirteen-column result the [Lean build commands](README.md#reproduction-and-formal-scope) compile both the concrete witnesses and the ground exclusion. To check an arbitrary fresh UNSAT proof, run `LEAN_PATH=.build lean --run CheckOrderCNF.lean WIDTH BITS` from the Lean directory to emit DIMACS, pass that formula to CaDiCaL with `--lrat`, then append the resulting proof path to the same Lean command. The checker uses the physical input to regenerate its formula in memory. The geometric interpretation of the order model follows Morgan's [Map Folding thesis](https://erikdemaine.org/theses/tmorgan.pdf#page=10).
