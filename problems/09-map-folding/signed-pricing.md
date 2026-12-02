# Optimizing signed crossings over orders that respect the creases

For a fixed physical input $I$, consider **all** total orders respecting its directed hinges. Each order gives a vector $S$ with one signed crossing value in $\{-1,0,1\}$ for each pair of same-page hinges. A fold gives the zero vector. Consequently a stronger version of the [signed LP test](signed-lp.md) asks whether the convex hull of these vectors contains zero. Equivalently it adds all linear ordering polytope constraints on comparison marginals: the unit comparisons force every order of positive mass to respect the hinges. Sufficiency of zero membership for unrestricted folding remains open.

Optimizing an arbitrary linear function of $S$ over these total orders is NP-hard, even for one fixed foldable MV pattern at each width and weights on one physical page of a single row. The signed-crossing-vector polytope on this family has extension complexity $2^{\Omega(n)}$. Both statements concern auxiliary optimization or representation. Neither excludes a polynomial algorithm for the original MV-only recognition problem.

## A face projecting onto every ordering of the marked hinges

Use $n=2(k+1)$ columns. Give every column transverse order $A<B<C$. Give the top and bottom rows rank arrows from even to neighboring odd columns, and reverse these arrows on the middle row. The local orientations are valid, and the [constant-profile construction](orientation-profiles.md) folds the whole input. Every topological order of the top row can also be extended to a topological order of all three rows by following it with topological orders of the middle and bottom rows.

On the same longitudinal page mark the top-row hinges $e_i=(a_i,b_i)=(A_{2i},A_{2i+1})$ for $0\le i<k$ and an anchor $e_*=(A_{2k},A_{2k+1})$. Write $S_{ij}=+1$ for $a_i<a_j<b_i<b_j$, $-1$ for the opposite interleaving and zero otherwise. The inequality $\sum_i S_{i*}\le k$ is valid. On its tight face every marked interval contains $a_*$ and ends before $b_*$. In particular all marked starts precede all marked ends. With $x_{uv}=[u<v]$, on these orders one has
$$
(S_{ij}+1)/2=(x_{a_i a_j}+x_{b_i b_j})/2 .
$$
Projection onto the left sides for $i<j$ therefore lies in the linear ordering polytope on $k$ elements: the right side is the average of its start and end permutation vectors. Conversely for any permutation $\pi$ put the marked starts in order $\pi$, then $a_*$, all marked ends in the same order $\pi$, then $b_*$. This respects every top-row arrow, extends to the full grid, and attains that permutation vector on the face. Taking convex hulls gives equality of the projected face and $\mathrm{LOP}(k)$. For $k=2h$, the face and projection monotonicity of extension complexity imply a lower bound $(3/2)^h$ on the original signed-vector polytope, where the physical width is $4h+2$. [Maksimenko](https://arxiv.org/abs/1704.06170) · [Kaibel and Weltge](https://arxiv.org/abs/1307.3543)

The same face argument survives preprocessing that adds **every individual comparison shared by all folds**. To see this, observe that any two nonadjacent top-row cells can appear in either order in an actual fold of this grid. The physical interval between them contains arrows in both directions. Cut the row at a boundary with the desired arrow direction. On each half construct a stamp fold by starting at its cut endpoint and successively inserting the next cell beside its predecessor on the required side. The cut endpoint is then extremal in its half. Stack the two halves in the order prescribed by the cut arrow. Private hinges stay in their respective blocks and cannot cross the joining hinge because its endpoints are extremal there. This orders the selected pair as desired. Extend the top-row fold to three row bands using its reverse on the middle row and its original order on the bottom row; the transverse hinges nest. This also shows that each nonadjacent within-row comparison can vary in each of the other two bands. Any universally forced cross-row comparison agrees with the band order because a banded fold exists. Therefore the permutation constructions above still respect all universally forced comparisons, including all those inferred by four-endpoint closure.

## A reduction using integer weights

Given a loop-free digraph on $k$ vertices with $m$ arcs, let $M$ be the maximum number of forward arcs in a permutation. Its minimum feedback arc set size is $m-M$: backward arcs always suffice, and any deletion leaving an acyclic digraph admits a topological order of the retained arcs. [Karp, *Reducibility Among Combinatorial Problems*](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf)

Maximize the score
$$
(2m+1)\sum_i S_{i*} + \sum_{(i,j)\in E} S_{ij},
$$
using $S_{ji}=-S_{ij}$ for a reversed pair. Losing one unit of anchor score costs more than the entire possible improvement $2m$ in the second sum, so every maximizer lies on the tight face. There the optimum of the second sum is $2M-m$ by the permutation projection. The score threshold version is thus NP-complete, since a proposed total order can be checked and scored in polynomial time. The input digraph occurs solely in the objective coefficients. In particular an unrestricted weighted-optimization oracle for separating the zero vector is already hard, even though zero belongs to the convex hull for every grid used in the reduction.

Run `python3 signed_pricing.py` for the physical encoding and exhaustive small checks. The checker verifies both the optimum and extension of the claimed order for every source permutation in the examples. [Implementation](signed_pricing.py)
