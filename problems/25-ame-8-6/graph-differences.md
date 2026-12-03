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

## Nondegenerate quadratic displacements force an impossible binary code

Use the ternary plane $Nw$ of [the grid construction](graph-grid.md) and the kernel displacement $h=(0,0,0,0,1,1,2,2)$. Replace the nine labels by $t_w=Nw+h f(w)$ with $w=(x,y)$ over the ternary field. **Every polynomial $f=ax^2+bxy+cy^2+dx+ey+g$ with $ac-b^2\ne0$ is excluded**, even with arbitrary complex binary coefficient vectors. The constant term just translates all labels by a local Pauli.

The six minimum-cut syndrome maps remain bijective because they kill h. On each minimum cut, tracing out the column trits eliminates all cross terms by disjoint column supports. Restricting to the row syndrome for w gives the binary four-bit marginal of the normalized branch equal to $I_{16}/16$. Each branch has squared norm $1/9$. Every bit pair belongs to one of these four-sets, since they comprise all unions of two of the four matched site pairs. All branches therefore have flat two-bit marginals.

To test off-diagonal transitions, fix a bit pair D and a nonzero label difference $u$. For any binary Pauli Q on D, take as unknowns $\langle b_{t+u}|Q|b_t\rangle$ for labels t with $t+u$ occupied. For each four-set A containing D and each ternary shift s supported on A for which $Gs+u$ is also supported there, the physical Weyl with exponents $(s,Gs+u)$ gives a homogeneous equation on these unknowns. Its action on graph labels shifts by u and contributes the phase $\omega^{-s\cdot t}$ times a scalar independent of t. The expectation vanishes by the AME marginal identity, including when Q is identity, since the ternary Weyl is nonidentity. Thus the coefficient rows are evaluation vectors of ternary characters. Simultaneous complex conjugation preserves their rank.

The [exact verifier](graph_label_erasure.py) enumerates all these rows and tests full column rank by reduction of the conjugated rows modulo seven with $\omega\mapsto2$. A nonzero maximal minor in this field proves full complex column rank. For all 162 nondegenerate choices after dropping the constant, every difference has full column rank on every one of the 28 bit pairs. The remaining 81 coefficient choices each leave at least one pair uncertified by this test.

Consequently all cross terms vanish on every bit pair for the nondegenerate choices. Taking Q to be identity makes the nine normalized branches orthonormal. Together with the flat diagonal marginals, the equations say precisely that their span is a pure eight-qubit distance-at-least-three code of dimension nine. The exact upper bound is eight. This contradiction applies to the indicated nonlinear supports. [Anglès Munné and Huber, Table 1 and §4.2(a)](https://arxiv.org/html/2603.19901v1#S4.SS2)

## Exhausting all functions in the chosen displacement direction

Keep the same plane N and displacement h, and now allow *any* function from the nine points of the ternary plane into the ternary field. All six minimum-cut syndrome maps still cover the full syndrome grid. Adding a constant to f translates all graph labels, a product of single-site phase gates. Fixing the value at zero leaves 6,561 functions.

The [enumeration](graph_label_functions.py) checks 753 representatives. Translating the argument by a plane vector and subtracting the resulting constant translates the physical label set by a common vector, after reindexing. This preserves difference multiplicities. In each erasure equation it also multiplies a row by a nonzero scalar, preserving rank. Enumerating each translation orbit explicitly therefore accounts for every normalized function.

| Result | Normalized functions |
|---|---:|
| Disconnected difference graph, hence impossible | 162 |
| Connected, all 28 pair erasures forced correctable, hence impossible | 4,410 |
| Connected with at least one unresolved pair | 1,989 |

Among the 1,989 remaining supports, 72 force correctability on 27 pairs. Nine force it on zero pairs by this off-diagonal test. The latter nine are the linear functions: their nine supports are planes, and direct evaluation on the nine linear functions gives zero fully certified pairs for each. No surviving support has been shown to realize the required binary encoding. These counts apply to this fixed plane and displacement direction. From the problem folder run `python3 -B graph_label_functions.py`.

## A two-branch swap bound excludes every unique difference

On the benchmark graph any minimal nine-label AME construction must have **each nonzero ordered difference occurring at least twice**. This applies even when the graph of repeated differences is connected. It reduces the preceding 1,989 undecided normalized displacement functions to 729.

To see the extra obstruction, take any two normalized binary branches $u,v$. Both are perfect on each four-bit set consisting of two whole matched pairs, by the minimum-cut equations. Write $p(S)=\operatorname{Tr}(\rho^u_S\rho^v_S)$. It equals the expectation of the partial swap on S in the product of the two branch states. Write $p_{k,j}$ for its mean over k-site sets containing exactly j whole matched pairs.

Average the positive product of the local operators $I\pm F_i$, where $F_i$ swaps the two copies of bit i. Assign both minus signs in one matched pair, both plus signs in another, and opposite signs in each remaining pair. Average over pair permutations and interchanges of the two sites within each pair. The coefficient of $p_{k,j}$ is the coefficient of $x^k y^j$ in
$$
 (1-2x+yx^2)(1+2x+yx^2)(1-yx^2)^2 .
$$
Each factor enumerates the possible selected sites within its pair. Expansion gives
$$
 0\le1-4p_{2,0}+8p_{4,1}-2p_{4,2}-4p_{6,2}+p_{8,4}.
$$
Here $p_{2,0}=1/4$ and $p_{4,2}=1/16$ by flatness. Also $p_{8,4}\le4p_{6,2}$: on each six-set S, flatten the two pure vectors as matrices U,V with four columns. Then $|\operatorname{Tr}(U^*V)|^2\le4\|U^*V\|_F^2$ by Cauchy–Schwarz. Consequently **$p_{4,1}\ge1/64$** for every pair of normalized branches, with arbitrary phases and no orthogonality assumption.

If the difference between the two labels occurs only once, the column Gram character equation on every full ternary cut forces the binary ranges on the row side to be orthogonal. Indeed both ternary flattenings are invertible there, so their column transition cannot vanish. All four-sets with exactly one whole matched pair are full ternary cuts. They would therefore have $p(S)=0$, contradicting the positive mean just proved.

Among the 6,561 normalized functions, 3,402 have a unique difference. Among the others, the previous two-site erasure test excludes 2,430. The [orbit enumeration](graph_label_functions.py) verifies the resulting 729 survivors. Their compatibility with the remaining Gram equations is open.

## Structure of the 729 surviving supports

For this displacement direction, the combined tests above have the following exact description. Represent each normalized function by its unique polynomial in x,y of individual degrees at most two. Of the 729 survivors, nine are linear, 72 have a rank-one quadratic part, and 648 have degree three. **Every cubic survivor consists of two parallel ternary lines and a third line of different slope.** In particular, seven of its nine labels lie in a single affine plane. No degree-four function survives.

Here the criterion for a cubic is that some direction in the input plane gives affine restrictions on all three parallel lines in that direction. This can be checked without interpolation: three successive values on a line sum to zero in the ternary field precisely when they form an arithmetic progression. The [enumeration](graph_label_functions.py) checks the equivalence of this polynomial criterion with survival of the quantum tests separately on every normalized function. The field sum of all nine function values extracts the coefficient of $x^2y^2$. When that vanishes, the sums weighted by x and y detect the cubic terms. At degree at most two, the centered differences recover the quadratic form and its determinant.

For a surviving cubic, the slopes on the three input lines take one value twice and a different value once. A line of slope s in a domain direction v maps to a ternary label line with direction $Nv+sh$. The two parallel images span an affine plane whose projection along h is bijective onto the domain. The third line meets this plane once, since its slope differs. Thus these 648 candidates are precisely identified two-label departures from planes within the tested family. The rank-one quadratics instead yield three parallel label lines along the kernel of the quadratic form. This description identifies candidate supports; the binary Gram equations still have to be solved.

For all these supports the [binary array parity test](binary-array-parity.md) rules out a common product basis with 16-word support on every binary branch, even with arbitrary complex phases.
