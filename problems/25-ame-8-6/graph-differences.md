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
