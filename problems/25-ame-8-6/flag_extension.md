# An obstruction to purifying a five-site marginal

Take a four-party AME of local dimension d. Regard it as an isometry V from one logical qudit into a triple A by multiplying its coefficient matrix by the square root of d. Translate V by a local Weyl basis on one chosen site of A, obtaining $V_u$, where u ranges over $d^2$ labels. On a separate pair B choose an orthonormal Bell basis $|u\rangle_B$. Consider the five-site mixed state
$$
\rho_{AB}=d^{-3}\sum_u V_uV_u^\dagger\otimes |u\rangle\langle u|_B .
$$
All its four-site marginals are flat. Indeed $V^\dagger E_i V= (\operatorname{Tr}E_i/d) I$ for every one-site operator on A by the two-site AME identities. Thus $V_u^\dagger V_v=\delta_{uv}I$, and their ranges partition the triple. Tracing one site of B leaves identity on A and the other site of B. Tracing one site of A leaves identity on the other two old sites for each normalized sector projector, again by the two-site AME identities of the four-party source.

Despite these identities, **no purification of this state on three further six-level sites can be AME(8,6)** when V is taken from Pandya's 60-entry tensor and the Weyl basis uses the displayed six-symbol labeling. This holds for all 12 ordered choices of logical site and translated site. [Source tensor](https://arxiv.org/html/2610.16673v1)

## A transition-space test allowing every purification

For any purification on a new triple C there are isometries $W_u$ into C with mutually orthogonal ranges, such that the purification is
$$
d^{-1}\sum_u |u\rangle_B\,(V_u\otimes W_u)|\Phi_d\rangle,\qquad
|\Phi_d\rangle=d^{-1/2}\sum_{k=0}^{d-1}|k,k\rangle .
$$
This parametrization follows from the Schmidt decomposition across AB and C. If the purification is AME, each marginal on A and one site j of C is flat. Tracing B separates the sectors. Taking entries between $V_u|k\rangle$ and $V_u|l\rangle$ gives $W_u^\dagger F_j W_u=(\operatorname{Tr} F_j/d)I$ for every single-site operator F.

For distinct u,v the off-diagonal Bell block of the marginal on both sites of B, site i of A and site j of C must vanish. For arbitrary one-site E,F this gives
$$
\operatorname{Tr}\!\left[(V_u^\dagger E_i V_v)^t (W_u^\dagger F_j W_v)\right]=0.
$$
The bilinear trace pairing is nondegenerate. If the three spaces of matrices $V_u^\dagger E_i V_v$ together span all $d\times d$ matrices, then $W_u^\dagger F_j W_v=0$ for every F. Already one j is enough for a contradiction. Across the cut $j\mid C\setminus j$, each column of $W_u$ has d orthogonal Schmidt vectors, and vectors from different columns are orthogonal by the diagonal-sector equation. The off-diagonal equation makes these vectors orthogonal also to all those from $W_v$. This would put $2d^2$ nonzero orthogonal vectors in dimension $d^2$.

## Exact evaluation

Only two of the 36 flags are needed. Choose the identity and the cyclic translation $k\mapsto k+1\bmod6$. Each of the three physical sites supplies its 36 matrix units E, giving 108 vectorized $6\times6$ matrices. Ignore the common scalar from normalizing V. The entries are in $\mathbb Z[\sqrt{2}]$ from the real source table. Reducing modulo 97 and substituting a square root of 2 gives rank 36 in every one of the 12 placements, proving complex rank 36 as well. Run `python3 flag_extension.py` from this directory. The verifier reads the existing coefficient table in [ring_search.cpp](ring_search.cpp).

This tests the full purification freedom on C. Other five-site marginals, including those obtained from a different four-party tensor or a different error basis, require their own transition-space test.

## Generic rotated Weyl bases

For a fixed placement, conjugate the full Weyl basis by an arbitrary one-site unitary U. The identity remains fixed and the cyclic shift becomes $UXU^\dagger$. Each minor used in the transition test is real-analytic in U. At least one 36-row minor is nonzero at the identity, by the exact calculation. Its squared magnitude is a nonzero real-analytic function on the connected group $U(6)$, so its zero set has Haar measure zero and empty interior. Full transition rank thus holds on an open dense set of rotations of full measure. The intersection of these sets over all 12 placements has the same properties. At exceptional rotations the stated test can be repeated with other sector pairs. The test imposed no restriction on the unitary identifying the three purifying sites with the 216-dimensional Schmidt space, so a change of basis mixing different sectors on those sites cannot evade it.

All **permutations of the six displayed basis labels** in the translated Weyl basis also fail. The optional replay `python3 flag_extension.py --relabelled` checks all 12 placements and all 120 cyclic orderings of the symbols. Rotating the list giving an ordering leaves its shift unchanged and changes its phase operator by a scalar, so this covers all 720 permutations. In every case at least one of $X,XZ,X^2$ paired with the identity gives rank 36. Here $X,Z$ refer to the translated Weyl basis in the permuted labeling. In addition to reducing $\sqrt2$ modulo 97, this calculation specializes a primitive sixth root to an element of order six in the same field.
