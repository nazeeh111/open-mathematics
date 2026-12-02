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

The [exact verifier](signed_hull.py) checks the full three-row LP on these entries. They give $x_{A_0 A_5}=1/2$ and $x_{A_0 A_6}=1$. The equality valid on every fold also holds on their entire convex hull, which therefore excludes this point. In particular the bounded LP has a fractional vertex on a fully prescribed input. A proof of decision equivalence would still be possible if every **nonempty** such LP had at least one integral solution. This example exhibits both an integral solution and the obstruction to integrality of the polytope. It leaves that decision question open.

## Reproduction and verification scope

From this folder, run the first two commands with Python alone. The optional third command uses the Python package `z3-solver` to repeat the rational and bounded-denominator feasibility queries.

~~~sh
python3 signed_hull.py
python3 signed_lp.py --verify-exclusions
python3 signed_lp.py --check
~~~

The [Lean 4 proofs](lean/SignedHinges.lean) establish the signed criterion for two hinges, the four-order decomposition at any common denominator and the equality of the two comparisons for every eligible sequence of seven distinct ranks. The fractional point, the physical witnesses and the Farkas sums are checked separately with exact Python arithmetic. The geometric interpretation of the order model follows Morgan's [Map Folding thesis](https://erikdemaine.org/theses/tmorgan.pdf#page=10).
