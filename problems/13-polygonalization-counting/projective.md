# Changing the affine chart

Changing the line at infinity yields a family of polynomially many unrestricted queries for a fixed point set. These queries cannot implement termwise linear edge filtering. The obstruction persists even when every affine chart is available.

Let $P=(p_0,\ldots,p_{n-1})$ be a rational point set in general position, with $n\ge 3$. Write its homogeneous column vectors as $\tilde p_i=(p_{i,x},p_{i,y},1)^\mathsf T$. Choose a rational row $\ell$ with $\ell\tilde p_i\ne0$ for every $i$ and complete it to the last row of a nonsingular matrix $M$. Apply $M$ and divide each transformed vector by its last coordinate. Define $\sigma_i=\operatorname{sgn}(\ell\tilde p_i)$. The orientation of a transformed triple is the original orientation multiplied in sign by
$$
\operatorname{sgn}(\det M)\,\sigma_i\sigma_j\sigma_k.
$$
Thus the cut of the vertex labels determined by $\ell$, considered up to complement, determines all segment-crossing tests. The other two rows of $M$ do not matter.

## Crossing conditions and chart enumeration

For disjoint edges $ab$ and $cd$, let $\alpha$ be the sign of
$$
\operatorname{orient}(c,d,a)\operatorname{orient}(c,d,b)
$$
and let $\beta$ be the sign of
$$
\operatorname{orient}(a,b,c)\operatorname{orient}(a,b,d).
$$
The edges cross in the chosen chart if and only if both $\alpha\sigma_a\sigma_b=-1$ and $\beta\sigma_c\sigma_d=-1$. Each disjoint pair of edges therefore forbids one combination of its two edge-cut bits. A tour's validity is a conjunction of these two-literal conditions, evaluated on the edge-cut bits of a realizable vertex cut.

There are exactly $1+\binom n2$ distinct cuts up to complement, including the uncut chart. In the space of rows $\ell$, the $n$ conditions $\ell\tilde p_i=0$ give $n$ great circles on the sphere of row directions. There is no triple intersection by general position. The first circle gives two regions and circle $k$ gives $2(k-1)$ new regions. Each region has a distinct sign vector because a strict sign vector defines a convex cone. Identify antipodal regions to identify opposite choices of all signs.

The cuts can be enumerated with rational representatives. For each pair $a,b$, perturb the line through $a,b$ so that $a,b$ attain each of the four possible side choices while the other signs stay fixed. Every chart cut occurs this way. The closed cone described by the corresponding weak inequalities is pointed, since the $\tilde p_i$ span $\mathbb R^3$. It is full-dimensional because the strict inequalities are feasible. Any extreme ray has two independent tight inequalities, and no nonzero row can make three tight. At this ray the other signs are strict, so the desired cut is one of its four perturbations.

Construct a rational affine function taking prescribed values $\pm1$ at $a,b$, add a sufficiently small rational multiple of it to the denominator for their common line, and preserve all strict signs at other points. The perturbation bound is given by the minimum of the absolute old denominator divided by one plus the absolute change at each unaffected point. The resulting denominator has polynomial bit length. Complete it to a nonsingular matrix using two of the standard basis rows.

## Two tours indistinguishable in every chart

Use the seven integer points in label order
$$
(2,3),\ (1,6),\ (4,1),\ (1,5),\ (6,4),\ (0,0),\ (2,1).
$$
The undirected tours $01462530$ and $01356240$ are both simple exactly in the uncut chart and the chart with cut $\{2,6\}$. This is their entire signature among the 22 charts. The first tour uses edge $14$ and the second does not.

For a fixed point set, let $V_\ell(C)$ be the indicator that the labelled tour $C$ is simple in chart $\ell$. The example proves that the indicator
$$
V_{\mathrm{uncut}}(C)\,\mathbf 1_{\{14\in E(C)\}}
$$
cannot equal any linear combination of the $V_\ell(C)$ as a function on individual tours, even if the coefficients depend on the point coordinates and on the queried edge. The two tours give the same input to every chart indicator and unequal outputs to the edge filter. Summing a termwise chart identity is therefore unavailable for this filter.

This is a termwise obstruction. It makes no claim about all algorithms using scalar counts and the input coordinates. In fact, for this general-position model the complete list of labelled cut partitions already determines the crossings of the original input without the counts. For any two disjoint-endpoint segments, a strict line separation exists exactly when the two segments are disjoint. Its induced cut on their four labels is visible among all cuts on the full set, because a strict separator can be perturbed off any other input point. Thus identical labelled cut domains imply identical original crossing tests, and hence identical counts for any fixed labelled edge restrictions. The cut domain is polynomial-size data from which the counts can still be expensive to compute.

The chart transcript does lose metric information at the count level. Match charts by their labelled cuts on the labelled unit square and its dilation by two. Their domains of cuts and unrestricted counts agree in every chart, whereas only the unit square has an induced unit-grid Hamilton cycle. This rules out deciding unit-grid Hamiltonicity from that transcript alone. A reduction that uses the input distances to choose new point sets or process the results can access information beyond the transcript.

## What one isolated-vertex flip retains

Suppose a line separates only one vertex $v$ from all the others, and let $a,b$ be the two neighbors of $v$ on the original convex hull. A labelled tour is simple in both the uncut and isolated-$v$ charts exactly when its two $v$-neighbors are $a,b$ and the remaining $a$–$b$ path is simple.

In projective coordinates each edge uses the arc between its endpoints that avoids the current infinity line. Edges with both endpoints outside $\{v\}$ keep their original arcs, since their endpoints remain on the same side of the new infinity line. Each edge incident to $v$ switches to the complementary arc of its projective line. If the tour is simple in both charts, the rest of its path must avoid the entire line of each attachment except at the intended endpoint. For an attachment ending at $a'$, the path after removing endpoint $a'$ remains connected and avoids that line. Its vertices all lie to one side, so $va'$ is supporting. The same holds for the other attachment, proving the specified neighbors. Conversely, for the two supporting attachments, the remaining path can meet either line only at the intended endpoint. A simple such path therefore gives a tour simple in both charts.

This describes an intersection of two validity sets. The two unrestricted counts supply the sizes of the two sets individually, so an additional identity controlling their union would be needed to use this overlap as an oracle.

## Verification

Run `python3 -B verify_projective.py` in this directory. The verifier constructs the rational affine charts independently of the crossing masks, checks all tours on the seven-point fixture against actual transformed determinant tests, checks the labelled transcripts of the two squares, and checks the isolated-vertex overlap on 60 seeded general-position inputs.
