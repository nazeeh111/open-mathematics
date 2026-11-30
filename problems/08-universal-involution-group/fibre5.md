# Fifth-layer involution fibres in the refined finite cover

Work in the order-$2^{268}$ [finite upper cover](pquot_refined_upper.g), of class ten. Write $M=\gamma_5$, $W=\gamma_6$ and $T=\gamma_{10}$. These are cover calculations. A defect found here would give a relation in every admissible quotient of this cover, including $G_4$ if it is finite. The tests concern actual involutions of the cover and allow them to have arbitrary preimages in $G_4$.

## Square-one lifts

For a square-one $x$, first find the fixed vectors of its action on $\gamma_r/W$ for $r=4$ or $5$. The cosets represented by these offset vectors $p$ are exactly those for which $(xp)^2$ belongs to $W$. For the square equation modulo $\gamma_{2r}$, the map
$$
p\longmapsto (xp)^2=p^xp
$$
is additive on the offset product coordinates, since $\gamma_r$ is abelian modulo $\gamma_{2r}$. The action of an offset $p$ on $W$ is trivial modulo the same term. Thus the first stage is a linear equation: the offset-square value in $W/\gamma_{2r}$ must belong to the image of $w\mapsto w^xw$. Projecting the joint kernel to the offset coordinates gives all candidates that survive the first stage. For each candidate, the exact square condition in the cover is another linear equation on $W$, using the action of $xp$.

The [bounded search](fibre5_probe.g) found a rank-13 subspace after this prefilter in the rank-24 fifth-layer offset space for the first mark and for a selected certified rank-three template. With its exhaustive option it checked all 8,192 offsets for each and found a square-one lift for every offset. The 196,608 partner checks and 1,836 additional checks in sampled fourth-layer fibres all passed.

## Basis certificate for the fifth layer

In the fifth layer $[M,M]\le T$ is central elementary abelian, and $W$ centralizes $M$. For each $r\in U'$ define a norm on $M$ by
$$
n_r(p)=r^{-4}(rp)^4=p^{r^3}p^{r^2}p^rp.
$$
This is multiplicative on $M$. Indeed, each conjugate of $p$ differs from $p$ by an element of $W$, so every commutator between a translate of $p$ and a translate of $q$ equals $[p,q]$. Sorting the products in $n_r(pq)$ into separate products of translates introduces six copies of that central element, whose square is one.

For a selected base involution $x$, choose square-one lifts $xp_i$ of a basis of the prefiltered offset space. For each $i<j$ also solve for a correction $w_{ij}\in W$ such that $xp_ip_jw_{ij}$ is square-one. If all these corrections exist, the product of the relevant $w_{ij}$ corrects the product $P$ of any chosen subset of the $p_i$. To see this, $p_i^x=p_i^{-1}$, so $P^xP$ is the product of the pairwise commutators $[p_i,p_j]$ in that subset. Since $W$ centralizes $M$, the correction adds the corresponding factors $w_{ij}^xw_{ij}$ and cancels this defect. All further lifts in the same fibre differ by an element of $C_W(x)$.

The [basis verifier](fibre5_basis.g) tests each lifted basis offset, each corrected pair offset and a basis of $C_W(x)$. These directions generate a subgroup containing every viable offset. For fixed base involutions $x,y$, a two-sided lifted pair has product $(xy)(p^yq)$. The homomorphism property shows that its fourth power is one if the checks pass on both sides. The reverse one-sided checks test the second side since $yqx$ and $xyq$ are conjugate.

The exact run used 12 base involutions, the four marks and eight certified rank-three template words. Each had a rank-13 prefiltered space and 259 directions, consisting of the baseline, 13 single lifts, 78 corrected pair lifts and 167 fixed directions in the sixth layer. All **37,296** checks passed. This verifies every pair of square-one lifts in the two-sided fifth-layer fibres above those 12 bases. The finite-case upper bound remains $2^{268}$.

Run from this directory using the same GAP and ANUPQ installation as the finite upper cover.

    gap -q -b -T -K 768m -c 'Read("fibre5_basis.g"); ForceQuitGap(0);'
