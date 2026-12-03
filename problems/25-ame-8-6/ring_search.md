# Four-node rings of six-level perfect tensors

Put two external legs and two internal bond legs at each of four nodes in a cycle, all of dimension six. Each node tensor is scaled so its three two-versus-two flattenings are unitary. The bond contraction is the ordinary equality pairing, with optional diagonal phases. Arbitrary permutations of the six basis labels can also be inserted at individual bonds for the geometry below.

In the external-pair versus internal-pair flattening, each node sends the 36 internal basis states to orthonormal vectors. The contraction is a sum of $6^4$ mutually orthogonal product vectors from assignments of the internal bond indices. Thus its norm is 36, and dividing by 36 normalizes the resulting eight-party tensor.

## The 27 cuts decided by the geometry

For any balanced cut with one entire node on each side, begin the row reduced density matrix by tracing both external legs at the full column node. Two-leg unitarity replaces the doubled node by identities on its two internal bonds. Each neighboring split node now has one traced external leg and one internal identity, so it is removed by the same argument. The propagation in both directions reaches the full row node, giving identities on all four row legs. There are $4\cdot3\cdot2^2/2=24$ such unordered cuts.

The cut with alternating whole nodes on the two sides is perfect. All four bonds cross the cut, and the local tensors act as unitaries on the two incoming bond halves per node. The other two cuts putting two whole nodes on each side have adjacent nodes grouped. Only two bonds cross each such cut. Within each side, the same local unitaries applied to the fixed internal Bell vector give an isometry on the two boundary indices. Hence the Schmidt spectrum is flat on rank 36, with purity $1/36$.

This leaves eight balanced cuts that split every node. The geometry guarantees 25 perfect cuts and rules out two.

## Exact all-split test for the 60-term real tensor

The local tensor data are from Table 1 of Pandya's explicit real AME construction. Before scaling to a unitary, its coefficients are in $\{0,\pm1,\sqrt2\}$. The verifier first checks each local Gram matrix exactly over $\mathbb Z[\sqrt2]$, obtaining $2I_{36}$ for the unscaled table. [Pandya, section II and Table 1](https://arxiv.org/html/2610.16673v1#S2).

For a fixed all-split row label and a fixed column label, the unscaled global entry is a sum over closed ring paths with those exterior labels. Each local unscaled tensor must be divided by $\sqrt2$, so the unscaled global row would need squared norm 16 if the split were perfect. Two kinds of witness are exact even when phases on the paths vary.

- If the paths at every column label are unique, the squared row norm is the sum of the path squared magnitudes.
- If some column has repeated paths, bound that column's squared magnitude by its number of paths multiplied by the sum of their squared magnitudes. A sum of these bounds below 16 rules out that row for every assignment of phases.

The code enumerates all $24^4=331{,}776$ ways to assign local tensor legs to the row external, column external, incoming internal and outgoing internal slots at the four nodes. Every configuration has a phase-independent diagonal witness. The first witness occurs at row 0 for 165,888 choices, at row 1 for 110,784, and at row 3 for 55,104, using base-six indexing. The test therefore covers each of the eight all-split cuts for every local leg orientation, with or without arbitrary diagonal bond phases. It also covers arbitrary phases on the same local support if the local tensors retain their perfectness and coefficient magnitudes.

The ring of these sparse real tensors with equality bonds and diagonal phases has exactly 25 of 35 perfect cuts. A separate seeded test allowed every bond to carry an independent random permutation of its six labels, and each node an independent random orientation. All 100,000 sampled choices also had a phase-independent witness. This leaves arbitrary bond permutations and general bond unitaries outside the exhaustive result.

## Reproduction

~~~sh
clang++ -O3 -std=c++17 -Wall -Wextra ring_search.cpp -o /private/tmp/ring-search
/private/tmp/ring-search
/private/tmp/ring-search 100000
~~~

The second run uses seed 25 with the local C++ shuffle implementation. [Source](ring_search.cpp).
