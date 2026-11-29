# Hardness routes for counting polygonalizations

Let $N(S)$ be the number of unoriented simple spanning polygons of a finite set $S$ of distinct rational points in general position. [TOPP Problem 16](https://topp.openproblem.net/p16) asks for the complexity of computing $N(S)$.

## A parsimonious obstruction

The function belongs to #P. Label the input points $0,\ldots,n-1$, guess a vertex sequence beginning with $0$, and require its second label to be smaller than its last. The canonicalization leaves one accepting witness per unoriented polygon. Test simplicity with exact orientation determinants on all disjoint pairs of edges.

The positivity problem is polynomial time. For $n\ge 3$, take a hull vertex $v$, and connect the other vertices in increasing angular order about $v$, closing both ends at $v$. All rays are distinct in general position, and the rays lie in a wedge of angle less than $180^\circ$. Each edge of the resulting path lies in the wedge between its two consecutive rays. The disjoint wedge interiors rule out crossings.

Thus a parsimonious reduction from #SAT to instances of size at least three in general position is impossible, because an unsatisfiable formula has count zero. If trivial zero instances with fewer than three points are admitted, such a reduction would decide SAT in polynomial time. This leaves reductions that can remove a positive offset or combine multiple target counts.

## Extracting an edge count with two oracle calls

Assume $|S|\ge 3$. Take $a,b\in S$ and a point $q$ in the relative interior of $ab$ on no other line spanned by $S$. Take rational probes $p_+$ and $p_-$ a sufficiently small distance from $q$ in opposite directions transverse to $ab$. Write $E_+$ for the number of polygonalizations of $S\cup\{p_+\}$ that use $ab$ and in which every neighbor of $p_+$ other than $a$ and $b$ lies on its side of $ab$. Define $E_-$ likewise. Then
$$
N(S\cup\{p_+\})-N(S\cup\{p_-\})=E_+-E_-.
$$

To prove the identity, keep the vertex labels fixed during the move. Only the orientation of the triple $a,b,p$ changes sign. Any crossing status that changes must involve a disjoint pair of edges with all three of $a,b,p$ among their endpoints. At the collinear position, the pairs $ap,bx$ and $bp,ax$ are disjoint for all $x\in S\setminus\{a,b\}$. Their crossing status therefore stays fixed close to $q$. For $ab,px$, the crossing test changes exactly according to the side of $x$ relative to $p$. The intersection of $px$ with the line $ab$, when it exists, tends to $q$ and so belongs to the interior of $ab$. A cycle lacking $ab$ has identical validity on both sides. A cycle using $ab$ with probe neighbors on opposite sides is invalid on both sides. At least one neighbor lies outside the endpoint pair, since otherwise the three edges form a triangle component in a cycle of length at least four. With all nonendpoint neighbors on the same side, a cycle can only be valid when the probe is on that side, and the contributions are exactly $E_+$ and $-E_-$.

The probes can be constructed with polynomial bit length. Try more than $\binom{|S|}{2}$ equally spaced rational interior points on $ab$ to find $q$ avoiding the other lines. In a rational transverse direction each orientation determinant involving the probe is affine in the displacement parameter. Take a positive rational step below every positive absolute root for the determinants involving lines other than $ab$. Computing the roots and taking half their minimum uses polynomial time and bit length.

If $ab$ is a hull edge and $p_+$ is on the side containing $S\setminus\{a,b\}$, any cycle through $ab$ on the positive side is counted by $E_+$, and $E_-=0$. The two counts thus give an exact edge-conditioned count on the **augmented** point set.

### Integer fixture and limit of the extraction

Use $S=((0,0),(6,0),(6,6),(0,6))$, edge $ab=01$, and $p_+=(3,1)$, $p_-=(3,-1)$, both labeled $4$. The complete canonical cycle lists are

| Point set | All polygonalizations | Using edge $01$ |
|---|---|---|
| $S$ | $0123$ | $0123$ |
| $S\cup\{p_+\}$ | $01234,01243,01423,03214$ | $01234,01243,01423$ |
| $S\cup\{p_-\}$ | $03214$ | none |

Run the verifier from this directory to reproduce these lists, check deletion of the probe, and test the signed identity on 120 seeded configurations with exactly one orientation sign change.

```sh
python3 verify_probe.py
```

Here the difference $4-1=3$ recovers the three augmented cycles using $01$, although the original point set has just one such cycle. The three positive cycles delete the probe to the same original cycle. Deletion can also create a crossing. Take the vertices $(-10,0),(10,0),(20,30),(-40,40),(50,70),(-20,30)$ in that order, and probe $(0,1)$ labeled $6$. The augmented cycle $0145263$ uses hull edge $01$. Deleting $6$ produces $014523$, where edges $45$ and $23$ cross. A hardness reduction through edge constraints still needs a way to translate augmentation multiplicities and impose a collection of constraints using polynomially many oracle calls.

## Why optimization hardness does not close the gap

[Fekete’s minimum- and maximum-area results](https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/2000-On_Simple_Polygonalizations_with_Optimal_Area.pdf) concern polygonalizations meeting an objective threshold. Their geometry supplies no immediate way to extract that subcount from $N(S)$.

[Itai, Papadimitriou and Szwarcfiter’s grid Hamiltonicity reduction](https://epubs.siam.org/doi/10.1137/0211056) gives another filtered family. Allow collinear consecutive vertices in this grid comparison. For integer lattice points, a tour of total length at most $n$ has $n$ unit edges, and unit horizontal and vertical lattice segments intersect only at shared lattice endpoints. Thus Hamilton cycles of the induced grid graph coincide with the length-at-most-$n$ polygonalizations. Stretching a unit square by a factor of two leaves its unique simple spanning polygon but changes its grid Hamilton-cycle count from one to zero. Any use of this reduction for the unfiltered count needs a mechanism that detects the length filter. In particular, the two-call probe identity above filters a single edge in an augmented configuration and supplies no such length mechanism by itself.
