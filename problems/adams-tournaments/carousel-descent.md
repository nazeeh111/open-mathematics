# Pairing cycle lengths in the regular carousel

Let the vertices be the residues modulo 2d+1, directed toward the next d residues. Every arc reversal strictly decreases the number of simple cycles of lengths L and L+1 combined for L=4,6,8,10 whenever those lengths occur. Every reversal also decreases the triangle count by one. Thus every edge decreases the sum of the counts through length eleven, at every order. This does not control the contribution from longer cycles. The combined statements for lengths six through eleven have an exact finite coefficient proof uniform in the order.

## Two lengths in arbitrary regular tournaments

The case of lengths four and five has a direct extension. In any regular tournament of odd order n≥5, every edge reversal gives

$$\Delta_4+\Delta_5\le(3-n)/4<0.$$

Let A be the adjacency matrix, K=A−Aᵀ, and u → v the designated arc. The walk-count comparison for these two lengths uses the uv-entry of A³+A⁴−(A³+A⁴)ᵀ. It equals (K−K³)/4 as a matrix. Indeed both sides vanish on the constant vector, and on its orthogonal complement A=(K−I)/2, so polynomial expansion gives the identity. Walks of length three between distinct endpoints are simple. A nonsimple walk of length four must repeat its first vertex at position three or its last vertex at position one, with positions starting at zero. Both repeat events require the direct edge from start to end. Each has t=(n²−1)/8 choices, the number of triangles through any one vertex. To see the latter count, sum the outdegrees of the out-neighbors and subtract the arcs internal to that neighborhood. The intersection of the two events has tₑ choices, the number of return triangles through u → v. The simple-cycle difference is consequently

$$\Delta_4+\Delta_5=(1-(K^3)_{uv})/4-2t+t_e.$$

At most n²−3n+3 terms of (K³)ᵤᵥ are nonzero. Of the two intermediate vertices the first may equal v or the second may equal u, giving 2n−3 possibilities in their union. Otherwise they are distinct and both outside the pair, giving (n−2)(n−3) possibilities. Each term is at least −1 and tₑ≤(n−1)/2. Substitution gives the bound.

## The active-pair expansion

Write the test arc as 0 → t in clockwise coordinates, 1≤t≤d. Multiply coordinates by two modulo n and put the resulting labels in their ordinary integer order. For i<j the arc points forward exactly when i and j have the same parity. Indeed the clockwise difference before relabeling is (j−i)/2 for an even difference and (j−i+n)/2 otherwise. The two distinguished labels are now 0 and 2t, both even.

The labels strictly between 0 and 2t comprise a=t−1 consecutive (odd,even) pairs followed by one unpaired odd label. The labels after 2t comprise b=d−t further consecutive (odd,even) pairs. Say a pair is active if its intersection with the path interior is nonempty. For a length set J let F_J(a,b) be the number of cycles lost minus those gained, restricted to lengths in J. Cutting at the distinguished edge computes it by return paths minus forward paths, keeping only nonempty interiors. For every a,b one has

$$F_J(a,b)=\sum_{i=0}^a\sum_{j=0}^b {a\choose i}{b\choose j}K_J(i,j),$$

where K_J(i,j) counts the same signed difference on i first-gap pairs and j second-gap pairs, with every pair required active. Once the two sets of active pairs are selected, discarding the other pairs preserves the parity and the relative order of all retained vertices, including the unpaired odd vertex. It therefore preserves all directed path constraints. Binomial inversion recovers K_J uniquely from the finitely many F_J(p,q) for p≤i, q≤j.

Take J={L,L+1} with L even. There are at most L−1 interior vertices, so all coefficients with i+j>L−1 vanish. **Those with i+j=L−1 vanish too.** Here only a path with exactly L−1 interiors can contribute, using exactly one vertex per pair and omitting the unpaired odd vertex. Fix the word of visited pairs between its endpoints. All these rank blocks and the two endpoints are distinct. Starting from an even endpoint, the parity of the next vertex must stay the same on a rank ascent and change on a rank descent. Thus there is exactly one lift if the prescribed final even parity is reached, and none otherwise. Reversing the word replaces its number of descents h by L−h. These have equal parity since L is even. Forward and return words pair bijectively.

Only coefficients with i+j≤L−2 remain. The [endpoint checker](carousel-descent-lengthcounts.cpp) evaluates the existing simple-path subset recurrence at all required orders through 19. For fixed start, each state counts directed paths with given endpoint and exact set of vertices visited after the start. Removing the last vertex proves its predecessor-sum recurrence. The [coefficient calculation](carousel-descent.py) applies binomial inversion to the return-minus-forward counts and checks nonnegativity of every coefficient, including all intermediate arc distances. For each of L=4,6,8,10 every coefficient with i+j=L/2−1 is strictly positive. Once n≥L+1 there are at least L/2−1 pairs to select, so some strictly positive term occurs. For example, at L=6 the nonzero rows indexed by i+j=2,3,4 are (4,4,8), (28,12,16,32) and (24,8,8,8,24), in increasing i. [Input counts](carousel-descent-lengthcounts.txt) · [All coefficients](carousel-descent-results.txt)

## Where the all-length proof stops

For J consisting of all lengths, the same inversion gives strictly positive coefficients for all 276 choices with i+j≤22. The [path-forest computation](regular-sign.md) supplies the [all-length inputs](carousel-descent-counts.txt) through order 47. There is no uniform degree bound for this expansion as the order grows. Positivity beyond the tested coefficients remains open.

A finer comparison preserving each exterior path segment already fails at clockwise distance two on nine vertices. In the switched labels take the arc 0 → 4 and require exactly the exterior runs (5), (7,6), (8), in any order. Here exterior means labels greater than 4. Direct enumeration gives six forward paths with those runs and just two return paths. Thus pairing gained cycles with losses must allow some change to this run data. [Explicit enumeration](carousel-descent.py)

## Reproduction

Run in this directory. The two inputs count a cycle once by cutting at the specified arc.

```sh
c++ -O3 -std=c++17 -Dmain=circulant_main -c circulant.cpp -o carousel-circulant.local.o
c++ -O3 -std=c++17 carousel-descent-lengthcounts.cpp carousel-circulant.local.o -o carousel-lengths.local
./carousel-lengths.local | diff - carousel-descent-lengthcounts.txt
c++ -O3 -std=c++17 regular-sign-carousel.cpp -o carousel-all.local
for n in $(seq 3 2 47); do ./carousel-all.local "$n"; done | diff - carousel-descent-counts.txt
python3 carousel-descent.py | diff - carousel-descent-results.txt
```
