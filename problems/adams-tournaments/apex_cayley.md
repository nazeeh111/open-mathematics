# Three equal blocks and one-vertex extensions

Let H be any nonempty tournament on b vertices. Form R from three disjoint copies A, B, C of H with all cross-arcs A → B → C → A. Some arc from A to B strictly decreases the total cycle count when reversed. If H is vertex-transitive, every arc from A to B does so. All three block pairs satisfy the same statements by rotation.

Write h_k for the number of ordered k-tuples of vertex-disjoint nonempty directed paths in H, including one-vertex paths. Set h_0=1 and h_k=0 for k>b. A path in R that starts in A and ends in B must advance cyclically through the blocks. With 3k+2 maximal block runs it visits A and B each k+1 times and C exactly k times. Assigning each block an ordered tuple of disjoint paths specifies the full path uniquely. Thus the number of such paths over all endpoint pairs is the sum of h_(k+1)² h_k for k≥0. For paths starting in B and ending in A there are 3k+3 runs and the corresponding sum is of h_(k+1)³.

For an arc a → b the change is the forward path count minus one (the direct arc itself), minus the return path count. Summing over all b² choices of endpoints gives

$$\sum_{k\ge0} h_{k+1}^2(h_k-h_{k+1})-b^2.$$

The identity 3v²(u−v)=u³−v³−(u−v)²(u+2v) bounds the sum before the final subtraction by 1/3, by telescoping. The total change across those choices is strictly negative. At least one reversal decreases the count. This conclusion also holds for three possibly nonisomorphic blocks having the same ordered path-tuple counts at every k, since those counts determine every term of the sum. When H is vertex-transitive, independent automorphisms of its copies identify all cross-arcs with the same source and target blocks.

## A symmetric path matrix

For an arbitrary tournament R let P_ij count directed simple paths of positive length from i to j, with diagonal zero. Put S=P+Pᵀ. Suppose R is vertex-transitive and S is strictly negative definite on the subspace of vectors with zero sum. Add any new vertex z, beating a nonempty proper set B of vertices of R. Then reversing some arc incident to z strictly decreases the cycle count.

Indeed P has constant row sum and constant column sum by transitivity, and these constants agree by summing over the entire matrix. Directed paths from B to its complement count exactly the cycles containing z. The corresponding reverse cut has equal weight by the row and column sums. Hence the cycle count through z is half the cut weight in the symmetric matrix S. Put x=1_B and p=|B|/|R|. If no single reassignment decreases the cut, then (S(2x−1))_i is nonnegative inside B and nonpositive outside. Multiplication by x_i−p and summation give a nonnegative value. Since S has constant row sum and x−p1 has zero sum, this value is 2(x−p1)ᵀ S(x−p1), strictly negative by hypothesis.

**Family satisfying this condition.** In the three-copy construction take H to be both vertex-transitive and arc-transitive. Then the full theorem holds for every tournament obtained by adjoining one vertex to R with arbitrary orientations.

The matrix S is constant on each off-diagonal block by independent automorphisms and is symmetric. Cyclic permutation of the blocks makes the common off-block entry independent of the block pair. Within each copy its diagonal is zero and its off-diagonal entries have a common strictly positive value by arc-transitivity and symmetry. Thus S is strictly negative on the vectors summing to zero in each individual block: if that common value is c, their eigenvalue is −c. (The subspace is zero when b=1.)

It remains to check vectors constant in each block with global sum zero. Let W be the total weight of ordered entries of S with both endpoints in A, and V the total with first endpoint in A and second in B. Then the eigenvalue on the two-dimensional space of block contrasts is (W−V)/b. Paths from A to A have 3k+1 runs and contribute h_(k+1)h_k² over all ordered endpoints. For k=0 remove the b singleton paths, which have length zero. Symmetrization doubles the result. From the earlier A-to-B and B-to-A counts, the difference is

$$W-V=-2b+\sum_{k\ge0}(2h_{k+1}h_k^2-h_{k+1}^2h_k-h_{k+1}^3)
      =1-2b-\sum_{k\ge0}h_k(h_k-h_{k+1})^2<0.$$

Here 2vu²−v²u−v³=u³−v³−u(u−v)². This completes the matrix check. For an apex beating everyone or losing to everyone, all cycles lie in R and the cross-arc theorem applies.

## Exact cyclic Cayley check

For each odd order 3 through 19, the [row generator](apex_cayley_rows.cpp) reuses the directed simple path counts from [the existing subset enumeration](circulant.cpp). Translation identifies the rows of S with cyclic shifts of its first row. Multiplication by a unit identifies equivalent choices of steps. The [integer check](apex_cayley.py) tests all leading principal determinants of the matrix of −S on the basis e_i−e_last. Its ij-entry is S_i,last+S_last,j−S_ij because S_last,last=0. Fraction-free elimination computes these determinants exactly. By Sylvester's criterion all positive pivots prove the required strict negativity. The [rows](apex_cayley_rows.txt) and [order totals](apex_cayley_results.txt) cover all 80 unit-orbit representatives of the 1,022 step sets. Every check passed. For an apex with uniform incidence the [previous cyclic Cayley enumeration](circulants.md) supplies a decreasing reversal internally.

```sh
c++ -O3 -std=c++17 -Dmain=circulant_main -c circulant.cpp -o apex_cayley.local.o
c++ -O3 -std=c++17 apex_cayley_rows.cpp apex_cayley.local.o -o apex_cayley.local
./apex_cayley.local 19 > replay-rows.local
diff apex_cayley_rows.txt replay-rows.local
python3 apex_cayley.py < replay-rows.local | diff - apex_cayley_results.txt
```
