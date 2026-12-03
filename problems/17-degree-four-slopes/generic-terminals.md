# Matching endpoints in a quartic frame

Let H be a simple graph of maximum degree at most four, and let T be a set of at least two vertices reserved as endpoints for additional edges. Write D for the total number of unused incidences at T, namely the sum of 4−deg(v) over T. In a drawing p fix the direction of each frame edge. Let d(p) be the dimension of the space of possible coordinates on T under these linear constraints, allowing all interior vertices to move.

**At a generic placement, d(p) ≥ ⌈D/2⌉.** Here generic means that the vertex coordinates are algebraically independent over the rationals. In particular, if the terminals are fixed up to translation and scale, they have at most six unused incidences. Interior vertices can have degree four. The [earlier six-incidence theorem](subcubic-terminals.md) allows every proper placement when the interior degrees are at most three.

There is a quantitative statement for every proper placement p. Let A be H with all pairs in T added as edges for the purpose of computing ranks. For J=H,A, let δ(J,p) be the generic rank of its edge-parallelism matrix minus the rank at p. Then

$$
d(p) \ge \lceil D/2\rceil -\delta(A,p)+\delta(H,p).
$$

Consequently, to lock T up to translation and scale in a placement with D spare incidences requires a rank drop of at least ⌈D/2⌉−3 in the augmented matrix, even if H itself retains generic rank. These ranks use supporting lines. The extra clique edges need not form a proper drawing.

## Proof

For each pair uv, the parallelism row sends coordinates q to det(pᵤ−pᵥ,qᵤ−qᵥ). Applying the same right-angle rotation in every pair of columns converts these rows, up to sign, to the usual planar bar rigidity rows. By Laman's theorem, at generic p a set of rows is independent precisely when its graph has at most 2|X|−3 edges on every vertex subset X of size at least two. Call a set of vertices tight in an independent graph if equality holds. [Laman, *On graphs and rigidity of plane skeletal structures*](https://doi.org/10.1007/BF01534980)

Choose a generic row basis for H, then extend it to a basis B for A by j clique edges. Thus j is the difference of generic ranks. Every pair of terminals lies in some tight vertex set of B. Indeed, a pair already in B is tight on two vertices. Otherwise adding the pair to B creates a dependence, so by the edge count it violates sparsity on a previously tight set containing both ends.

T lies in a single tight set. Two tight sets with at least two common vertices have tight union by counting edges and using sparsity on their intersection. Choose an inclusion-maximal tight set X containing two terminals a,b. If another terminal c lies outside X, take tight sets Y containing a,c and Z containing b,c. Neither Y nor Z can meet X twice, by maximality. If Y and Z meet twice their tight union meets X at a and b and can likewise be merged. In the remaining case the three pairwise intersections are the distinct singletons a,b,c. Their edge sets are disjoint and their edge counts add to 2|X∪Y∪Z|−3. Sparsity makes the union tight, again contradicting maximality.

Within X there are at least 2|X|−3−j edges of H. Counting the degree budget on X gives

$$
D\le 4|X|-2|E(H[X])|\le 6+2j.
$$

At any placement of distinct points, retain the actual rows of H and add the terminal clique rows. Restricted to the kernel of the H rows, their rank is rank(A,p)−rank(H,p). This map factors through the projected terminal space and has the two translations and the reference placement in its kernel there. These three vectors are independent because two terminals are distinct. Therefore d(p) is at least three plus the actual rank difference. Substituting the generic rank difference j and the two rank drops proves both claims. In a proper drawing the strict vertex distinctness and positive vertex-to-nonincident-segment clearances persist under small perturbations. Thus every extra dimension gives a proper local motion of the terminals.

## Consequence for the lower-bound strategy

[Pach and Pálvölgyi](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v13i1n1) attach a large matching to a frame of maximum degree four, producing degree five. To implement that count while keeping degree four and locking only the endpoints, a linear number of spare incidences now requires a linear augmented rank drop. The [quartic terminal chain](rigid-terminals.md) realizes this exceptional behavior for particular assigned directions. The estimate does not decide which direction assignments a drawing using a bounded number of slopes can choose.

## Sharpness on the same graph at two placements

For the chain of N twelve-vertex blocks described in the link above, let T contain the four readout vertices in each block. Its 2N+6 unused incidences are all at T. The specified chain placement has terminal dimension three. Indeed the readouts move by one common translation and scale. After they are pinned each block retains precisely one scalar parameter by the two-diamond formula in the chain proof. The joining edges touch only pinned vertices. This gives N independent internal motions and no others, hence full row rank 24N−(N+3)=23N−3.

Now place vertex i at (i,i²) in block order, starting at zero. No three points are collinear. The exact local checks in [generic_terminals.py](generic_terminals.py) suffice for every N. The first block has 20 independent direction rows. For a subsequent block the 20 internal rows and three incoming rows have rank 23 even when restricted to its 24 columns. These ranks persist under a shift of indices by h, since the parabola shift (x,y)↦(x+h,y+2hx+h²) is invertible affine and preserves all parallelism equations under the corresponding change of variables. In any row dependence, inspect the last block's columns to remove its 23 rows, then proceed backwards. This proves full row rank 23N−3. Pinning the four readouts of a single block gives rank 24, so pinning T leaves no motion. The terminal dimension at this one integer placement is therefore exactly N+3.

In particular the generic free matrix also has full row rank. Its whole motion space has dimension N+3. The generic lower bound is N+3, proving equality for every chain length. At both exhibited placements the readouts include a noncollinear triple, so fixing all their pair directions gives exactly the three translation and dilation parameters (fix a triangle first, then intersect two lines to each further point). The augmented rank thus drops by exactly N at the specified chain placement compared with the generic one.

Run `python3 generic_terminals.py` from this directory to verify the two local ranks and compare both complete placements for N=1,2,3,4,6. The check uses rational Gaussian elimination. The parabola placement witnesses maximal ranks without any algebraic-independence assumption.

## A common finite palette realizes the entire range

The preceding generic comparison leaves a question about few-slope drawings: does bounded palette size alone limit how far terminal dimension can vary? For every N, the *same 17 rational directions*, with the *same point set and the same labeled terminal positions*, allow every terminal dimension from 3 through N+3 on the same chain. In particular, bounding the number of directions gives no constant upper bound on the amount by which terminal dimension can vary.

Use the original integer block or exchange the positions of its vertices U₂ and U₃. Leave the four terminal positions unchanged and translate block i by i(50,7). The exact replay above checks that both blocks have 20 independent edge rows. With the terminals pinned, the original block has nullity one and the exchanged block has nullity zero. For every ordered pair of block types, the 20 internal rows of the second block together with its three incoming rows have rank 23 on the second block's columns. The two-block drawings are proper. Their combined palette adds only slopes 1 and 4/3 to the fifteen directions of the original chain. Each block lies in an x-interval of width less than 50. An internal edge can meet vertices only in its own block, and a joining edge only in the two blocks it joins. Thus the local properness checks cover all lengths.

For any word in the two block types, eliminate the last block's rows and work backwards as in the preceding rank argument. The full motion space has dimension 24N−(23N−3)=N+3. Pinning the terminals makes the block kernels independent since every joining edge has two pinned endpoints. With s original blocks the pinned kernel has dimension s. The terminal dimension is therefore N+3−s, proving the claim. Each drawing fixes its own edge directions when computing the motion space; the common palette allows the choice of labels to vary between drawings. A matching-based lower bound must control that choice on its proposed hard family.

Nazeeh Abdul-Hadi selected the ordinary degree-four question and its drawing conventions. OpenAI Codex derived this application of Laman's theorem and carried out the checks. The general inequality has a written proof. The absolute slope bound remains open.
