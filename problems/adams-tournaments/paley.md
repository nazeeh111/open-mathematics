# Arc-transitive field examples

In the Paley tournament on the finite field of order q congruent to 3 modulo 4, x beats y exactly when y−x is a nonzero square. Translation and multiplication by a nonzero square are automorphisms, so every arc is equivalent to 0 → 1. After translating the paths to start at zero, their two endpoints are 1 and −1. For q = 27 the additive group is the three-dimensional vector space over the field of three elements. Its presentation in the checker uses t³ = t+1. The cubic t³−t−1 has no root modulo 3, hence is irreducible.

For e equal to 1 or −1 let F(e,S) count simple paths from 0 to e with interior vertex set exactly S. For empty S this is the indicator that e is a square. Otherwise sum over z in S with z → e. Ending the shortened path at z leaves the interior S minus z. Normalize by the unique multiplier h satisfying hz = 1 when z is square and hz = −1 otherwise. Since −1 is a nonsquare, h is always square. Applying this automorphism identifies the shortened-path count with F(hz,h(S minus z)). The smaller cardinality makes this an acyclic recurrence. The implementation precomputes the bit permutations for each possible predecessor, erasing z during the permutation. It stores two arrays with 2^(q−2) entries each (512 MiB combined at order 27) and checks every integer addition for unsigned 64-bit overflow.

For k ≥ 1, sum F(e,S) over sets of size k. For e = 1 this gives cycles of length k+2 gained on reversing 0 → 1. For e = −1 it gives those lost, since translation by −1 sends paths from 1 to 0 to paths from 0 to −1. Each cycle touching the distinguished arc has a unique starting position after it. Summing the differences over the printed lengths gives the change for every single arc. The original number of cycles at length L may also be recovered as q(q−1) times the lost count divided by 2L, by counting cycle/arc incidences.

Every reversal strictly decreases every length in these two field examples.

| Order | Gained | Lost | Signed total change |
|---|---:|---:|---:|
| 23 | 191,997,735,035,665 | 231,324,669,164,902 | -39,326,934,129,237 |
| 27 | 3,779,681,604,343,676,574 | 4,419,666,472,881,386,779 | -639,984,868,537,710,205 |

The direct cycle enumerator in `triangle_drift.py` also reproduced the compiled program’s length-specific differences for orders 3, 7 and 11.

Build and replay from the problem directory.

```sh
c++ -std=c++17 -O3 paley.cpp -o paley.local
./paley.local 23 | diff - paley23.txt
./paley.local 27 | diff - paley27.txt
```

## Three lengths in all doubly regular tournaments

Suppose a doubly regular tournament on q = 4t+3 vertices has outdegree d = 2t+1 and exactly t common out-neighbors for every pair. For any arc its reversal changes the counts at lengths 3, 4 and 5 by −1, −t and −qt, respectively. The formulas also give zero when the latter lengths exceed q.

Indeed, with adjacency matrix A, the common-neighbor hypothesis gives AAᵀ = (t+1)I+tJ. Substituting Aᵀ = J−I−A and AJ=dJ yields A² = (t+1)(J−I)−A. Thus each power has the form aJ+bA+cI. Multiplying by A takes the coefficient pair (b,c) to (c−b,−(t+1)b). In powers two, three and four the coefficients b are −1, −t and d. For an arc u → v, b is the number of walks from u to v minus the number from v to u at that power.

Between distinct endpoints every walk of length two or three is simple because loops and opposite arcs are absent. For length four, a nonsimple walk from u to v repeats its initial vertex at position three or its final vertex at position one (positions start at zero). Either requires u → v. In either case there are d(t+1) choices, since each vertex lies on d(t+1) triangles: each of its d outgoing arcs admits t+1 two-edge return paths by the formula for A². Both repeats occur for t+1 walks of the form u,v,w,u,v. Subtracting the union gives the simple path difference d−(2d−1)(t+1) = −qt. Closing at the distinguished arc converts the three path differences to the asserted cycle changes. Counts at greater lengths still enter the unrestricted comparison.

## A uniform estimate at each fixed length

Let D_m be the signed change for cycles of length m+1 on reversing any specified edge of a doubly regular tournament of order q. Put M = m(m+1)/2. For every m ≥ 4,
```
|D_m + 2 d^(m−1)/q| ≤ (M²+2M+4) q^(m−5/2).
```
Consequently every individual edge strictly decreases the count at that length whenever 2√q > (M²+2M+4) 3^(m−1). Here d ≥ q/3. This covers any fixed finite collection of lengths for all sufficiently large q, leaving longer cycles in the total.

**Proof.** Write a_r for the constant diagonal entry of A^r and b_h for its forward entry minus reverse entry at power h. On the orthogonal complement of the constant vector, A satisfies A²+A+(t+1)I=0, with roots (−1±i√q)/2 of modulus ρ = √(t+1). The adjacency matrix is normal since Aᵀ = J−I−A commutes with A. The spectral theorem thus gives |a_r−d^r/q| ≤ ρ^r. Expressing A^h as a linear combination of I,A,J and evaluating at the two conjugate roots gives |b_h| ≤ 2ρ^h/√q. Both conjugate eigenvalues occur since A is real and the orthogonal complement is nonzero. Also a_r ≤ q^(r−1) for r ≥ 1 by choosing the internal vertices of a closed walk.

Start with all walks from either ordered endpoint to the other. For each pair of positions i < j subtract walks with the same vertex at those positions. With r = j−i, the number for fixed endpoints u,v is exactly a_r (A^(m−r))_uv. To see this, condition on the repeated vertex x and excise the closed subwalk rooted there. Its count a_r is independent of x. Distances 1 and 2 have zero count. Distance m is impossible for distinct endpoints. The two pairs at distance m−1 together contribute 2a_(m−1) to the forward-minus-reverse subtraction because b_1=1.

The error of subtracting single equalities is bounded at either ordered endpoint by the sum over pairs of distinct equalities of their intersection counts (the first two Bonferroni inequalities). Two distinct identifications merge at least two vertices among the m+1 positions. If they identify the endpoints the count is zero. Otherwise at most m−3 free vertex labels remain, giving at most q^(m−3) possibilities. Thus the absolute error in the difference is at most M² q^(m−3).

The unrestricted walk difference contributes |b_m| ≤ 2 q^((m−1)/2). Replacing 2a_(m−1) by 2d^(m−1)/q costs at most 2 q^((m−1)/2). For an equality of distance 3 ≤ r ≤ m−2 put h=m−r ≥ 2. Its absolute contribution is at most 2 q^(r−1+(h−1)/2) ≤ 2 q^(m−5/2). There are at most M such equalities. Since (m−1)/2 ≤ m−5/2 for m ≥ 4, summing proves the estimate.

## Exact small-length extension

The supplementary [partition enumeration](paley_patterns.py) obtains the forward-minus-reverse path differences at lengths m+1 = 3 through 7 for every doubly regular tournament. The coefficients below multiply the binomial basis binom(t−1,j) in increasing j, for t ≥ 1. Every row has a negative constant and all further coefficients are nonpositive.

| Cycle length | Coefficients |
|---|---|
| 3 | −1 |
| 4 | −1, −1 |
| 5 | −7, −15, −8 |
| 6 | −5, −57, −100, −48 |
| 7 | −7, −207, −776, −960, −384 |

The partition Möbius formula counts injective walks by summing unrestricted walks on quotients of the position set. Each partition receives the product of (−1)^(s−1)(s−1)! over its block sizes s. This follows by inclusion-exclusion, or by summing signs of permutations of each set of equal labels and canceling whenever any equality class is nontrivial. The code enumerates partitions by first-occurrence labels. A block containing positions one or two steps apart imposes a loop or digon and contributes zero. An equality of the two terminal positions likewise contributes zero to counts with distinct endpoints.

Edge factors on the quotient have kernels in the span of I,A,J. Parallel factors multiply entrywise. Summing out a degree-two internal vertex is ordinary matrix multiplication after orienting the two factors along that path. A vertex of degree one contributes a constant row sum, and an isolated vertex contributes q. These operations compute the two pinned homomorphism counts exactly whenever all internal vertices can be eliminated. The checker tests this condition on every quotient. Each eliminated internal vertex adds at most one to the total polynomial degree in t, since the matrix product coefficients and row and column valencies are linear in t. Thus degree at most m−1 suffices, and forward differences from m evaluations determine all binomial coefficients exactly. Run `python3 paley_patterns.py` to reproduce the rows. The same elimination stops on a rooted four-vertex quotient at cycle length eight.
