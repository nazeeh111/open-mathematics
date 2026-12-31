# Forcing from three percent of each row

A monochromatic unit pair is forced by a small part of the [wave](wave.md). The other points may choose freely among all six labels. We first give the mechanism in isolation.

## Moving horizontally

Write the labels as $A_0,A_1,A_2,B_0,B_1,B_2$ with indices modulo three. Suppose that on **every integer vertical translate** of an open rectangle $J\times I$ only the three $A$ labels occur in a proper colouring. Suppose also that on each translate by $(0,k)$ of $\{x_0\}\times I$, with $x_0\in J$, the colour is $A_{2k}$. Then the entire translate of $J\times I$ has colour $A_{2k}$.

Indeed fix any target $(u,y+k)$ and divide the horizontal displacement $u-x_0$ into $n$ equal steps of length $s=|u-x_0|/n<1$. Put $\epsilon=1-\sqrt{1-s^2}\le s^2$. A point at the new horizontal position is at distance one from the two previous positions at vertical offsets $\pm(1-\epsilon)$. Their labels are the other two if the preceding assertion is known on the interval of heights enlarged by $\epsilon$. Starting at $x_0$, induction therefore proves the assertion at step $j$ for all $k$ and heights in $I$ at distance greater than $j\epsilon$ from its complement. Take $n$ so large that $n\epsilon\le |u-x_0|^2/n$ is smaller than the distance of $y$ to that complement. This proves the claim pointwise, with no measurability requirement.

## A sparse prescription

Fix $0.923\le w\le0.924$. For every $i,k\in\mathbb Z$ use the following two coordinate frames from the wave.
$$
 \begin{array}{c|c|c|c}
 \text{family}&v&t&\text{label}\\\hline
 A&u-2wi&y-3i/4-k/2&A_k\\
 B&2w(i+1)-u&y-3i/4-k/2+1/4&B_k
 \end{array}
$$

**Theorem.** There is no proper colouring of the plane obeying these labels merely on the central rectangles
$$
 .485w<v<.515w,\qquad 0<t<1/2 .
$$
In fact it suffices to prescribe the open horizontal segments at the 48 heights $t_j=(j+1/2)/96$, $0\le j<48$, thickened in height by **any** common positive amount less than $1/192$. Thus one can impose the pattern on a set of arbitrarily small area fraction. All other points, including all boundaries, are free to choose any of the six labels. This is a forbidden local pattern, with the same assumptions repeated in the indicated lattice. A general colouring need not have this pattern.

## Proof by integer propagation

The statements propagated are of the following form. At height $t_j$ an open interval $L<vN/w<R$ in the first slot $A(0,0)$ has label $A_0$, with $N=10^8$. The same is true throughout the open vertical band of chosen half-height about $t_j$, and for all copies in the table, using the corresponding label. Include the height reflected about $1/4$ in local coordinates. Store only $0\le j<24$.

One may prove each extension in $A(0,0)$ and then use its images under the symmetries of the hypotheses. These are translations by $(2w,3/4)$ and $(0,1/2)$ and the two reflections $u\mapsto-u$ and $y\mapsto1/2-y$. The translations respectively preserve labels and increase both subscripts by one. The first reflection exchanges $A_k$ with $B_{k+2}$. The second sends $A_k$ to $A_{-k}$ and $B_k$ to $B_{1-k}$. This justifies using the same intervals for every copy by induction. The unknown colouring itself need have none of these symmetries.

Consider a target interval $(X,Y)$ at level $j$ where $A_0$ is already forced. For each integer $-96\le n\le96$ use a unit step with vertical component $n/96$. The new height in column $2i+\delta$, $\delta=0,1$ for $A,B$ respectively, is in row $k$ at level $p$ given by
$$
 j+n-72i+24\delta=48k+p,\qquad 0\le p<48 .
$$
The signed horizontal component in scaled coordinates is one of
$$
 \pm\frac{N}{w}\sqrt{1-(n/96)^2}.
$$
Bound it by integers $a\le b$ using the two extreme widths and integer square roots. Given an already forced interval $(L,R)$ at level $p$, reflect it to $(-R,-L)$ for family $B$. Write $(l,r)$ for the resulting interval. Translation gives the certified interval
$$
 (2N(i+\delta)+l+b,\ 2N(i+\delta)+r+a)
$$
of targets at which the corresponding colour is excluded. Indeed the actual horizontal shift lies in $[a,b]$ and both signs are used. Vertical errors are zero because the levels were chosen with a common denominator. The band about the height is unchanged.

Keep just columns $-2,\ldots,2$ and just those excluded intervals overlapping $(X,Y)$ in a nonempty open interval. If any excludes $A_0$, the proof ends with a contradiction. Otherwise for each of the three $B$ labels take the union of its exclusions and $(X,Y)$. This union is an interval since each piece overlaps $(X,Y)$, which already has colour $A_0$. Intersect the three intervals. On the result only $A$ labels remain, also on every integer vertical translate. Those translates permute the three $B$ labels and the initial $A$ label becomes $A_{2k}$ on translation by $k$. The horizontal argument now extends the forced $A_0$ interval to the whole intersection. One may truncate to $(-N/2,3N/2)$ to keep the search bounded.

The [standalone integer computation](checks/propagate.py) uses this rule, updating the 24 levels in increasing order. On sweep 74 at level zero the current interval meets an exclusion of its own label on $(256989,371141)$ in scaled coordinates. See the [output](checks/propagate.json). All contacts use the true unit circle. Integer rounding only narrows certified intervals. The calculation proves the theorem.

The prescription on infinitely many copies simplifies the induction. For a fixed half-height of the bands, only finitely many copies are actually necessary. Start from the centre of the final open contradiction and trace each inference backwards. A horizontal extension at a fixed interior height requires a finite number of exact unit steps as in the first paragraph. A colour exclusion uses one preceding forced point. The finite sequence of extensions then gives a finite proof tree. This observation supplies no small numerical bound on that tree.
