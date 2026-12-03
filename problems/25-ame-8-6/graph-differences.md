# Cross-rank obstruction for graph labels with distinct differences

Start with any eight-qutrit graph basis, with symmetric graph matrix over the field of three elements. Select distinct labels $t_j$ for which all nonzero ordered differences $t_i-t_j$ are distinct (a Sidon set). Couple these vectors to **arbitrary complex eight-qubit vectors** $b_j$, absorbing weights into the latter. If the resulting sum is AME(8,6), the ternary graph must have the same cross rank on every balanced cut.

Fix a cut, write $r$ for its ternary cross rank, and flatten each $b_j$ as a 16-by-16 matrix $M_j$. Put $p_j=\|M_j\|_F^2$. Each normalized trit graph vector has $3^r$ equal Schmidt coefficients in magnitude on this cut. Its row support is one of $3^{4-r}$ mutually orthogonal subspaces of dimension $3^r$, indexed by the phase character on the cross kernel. This follows by Fourier transformation of the cross bilinear form after removing the within-side phases. Column supports have the analogous description. See the [syndrome calculation](graph-grid.md).

In the row Gram matrix each reduced trit transition $D_{ij}=\operatorname{Tr}_{\rm col}|t_i\rangle\langle t_j|$ transforms by the character indexed by $t_i-t_j$ under conjugation by the row restrictions of the graph stabilizers. Indeed each full stabilizer factors across the cut and the column conjugation disappears under partial trace. Character averaging of the target identity retains just the diagonal terms. Restricting to any one row syndrome c therefore gives
$$
 \sum_{j\in c}M_j M_j^*=\frac{3^r}{1296}I_{16}.
$$
In particular the total probability in each row syndrome is $3^{r-4}$.

For distinct labels in the same row syndrome, the **column** reduced trit transition is nonzero. In matrix notation it is, up to transpose or conjugation, the product of the adjoint of one trit flattening with the other. Both flattenings map onto the same nonzero row space, so this product cannot vanish. In the column Gram equation its nontrivial character occurs just once by the Sidon hypothesis. Averaging against that character gives $M_i^* M_j=0$. Thus the matrices in any one row syndrome have mutually orthogonal ranges. The displayed identity forces each $M_j M_j^*$ to be $3^r/1296$ times its range projection. Consequently
$$
 p_j=\frac{\operatorname{rank}(M_j)}{16\cdot3^{4-r}}.
$$

Take a cut of maximum cross rank R. All probabilities have denominator dividing $16\cdot3^{4-R}$. On any cut of rank $r<R$, adding probabilities over a row syndrome must give $1/3^{4-r}$. Its denominator does not divide the former integer. This contradiction proves the obstruction.

For the [benchmark ternary graph](candidate.py), 32 complementary cut pairs have rank four and three have rank two. For example, the zero label and the first five coordinate vectors form a six-element Sidon set: the signs and positions of the nonzero entries distinguish all 30 ordered differences. No choice of the six binary coefficient tensors works. The conclusion holds for any Sidon set on that graph. Sets with repeated differences allow cancellation between transitions and remain candidates.

## Minimal supports with repeated differences

Let $r_0$ be the least balanced cross rank of the ternary graph. The diagonal character equation above applies to any support, even when differences repeat, since only identical labels give the trivial character. Thus at least $3^{4-r_0}$ labels are needed. If exactly this many occur, the row syndromes of a minimum-rank cut must each contain one label of weight $3^{r_0-4}$.

Consider now a cut of rank R and one of its row syndromes c. It contains exactly $m=3^{R-r_0}$ labels, since their weights sum to $3^{R-4}$. Join two labels in c if their ordered difference occurs more than once among ordered pairs of distinct labels **in the entire support**. This graph must be connected.

Indeed, for labels in distinct components their difference is unique and their row syndromes agree. The column character argument above forces their binary matrices to have orthogonal ranges. For a nonempty component D the sum of $M_jM_j^*$ over its labels must therefore be $3^R/1296$ times the projection onto the sum of their ranges, by the row diagonal equation. Its trace is $|D|3^{r_0-4}$. The projection consequently has integer rank $16|D|/m$. Since m is a power of three, m divides $|D|$. Only the full class c is large enough.

For the benchmark graph this rules out **every single-label change** from any affine ternary plane of nine labels to a point outside that plane, with arbitrary binary coefficient vectors and arbitrary phases. A rank-four cut has a single class containing all nine labels. The outside point is isolated: modulo the direction space of the plane, differences to the eight retained points lie in a nonzero coset, their negatives in another, and internal differences in the zero coset. The eight differences within either nonzero coset are distinct.

In particular, start with the [explicit plane](graph-grid.md) and replace its zero label by $(0,0,0,0,1,1,2,2)$. The [verifier](graph_label_components.py) checks that this support still fills all nine trit syndromes on both sides of all three minimum-rank cuts. Its component sizes on a rank-four cut are one and eight. Thus preserving all six syndrome bijections leaves a further obstruction to an AME. Run `python3 -B graph_label_components.py` from the problem directory.
