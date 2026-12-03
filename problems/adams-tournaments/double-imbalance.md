# Matched-edge descent through cycle length eight

For *every* base tournament Q, reversing any matched arc in its [regular double](paired-extension.md) strictly decreases the number of simple directed cycles at each length from three to the smaller of eight and the order of the double. The bound here concerns equality of paired endpoint counts. The finite control below also tests the full all-length inequality.

Delete the endpoints of the matched arc in D(Q), obtaining T=D(H) for the base H with the corresponding index deleted. For a vertex v in T, let hₗ(v) count directed simple paths of length ℓ that start at v plus those that end at v, counting the singleton twice at length zero. By the paired-edge comparison, twice the signed change at cycle length ℓ+3 is a sum of hₗ(i₀)−hₗ(i₁), with an independently chosen sign for each pair, minus hₗ(w). Thus it suffices to show the paired differences vanish for 0≤ℓ≤5. The Hamilton cycle described in the [paired construction](paired-extension.md) supplies a path at w at each feasible length. For an empty remaining base only w remains and the singleton supplies the needed path.

## Closed walks at the two copies

Write S for the skew sign matrix with Sᵢⱼ=1 when i beats j, −1 when j beats i, and zero diagonal. Let e be the sum of the standard unit vectors at i₀ and i₁. The two copies have opposite relations to every outside vertex, and i₀ beats i₁. Hence Se is the unit vector at i₀ minus the unit vector at i₁. For any even power S²ᵏ its diagonal difference at the two copies equals eᵀ S²ᵏ Se, since S²ᵏ is symmetric. This is zero by skew symmetry of S²ᵏ⁺¹. Odd powers of S have zero diagonal.

The double is regular, so its sign matrix annihilates the all-ones matrix J on both sides. Its ordinary adjacency matrix is (J−I+S)/2. Consequently every power of the adjacency matrix has equal diagonal entries at the two copies: expanding in the three commuting matrices yields combinations of J, I and powers of S. In particular all rooted closed-walk counts agree. For lengths three through five, each rooted closed walk in a tournament is simple apart from returning to its root. Any further repetition would split it into two nonempty closed walks, each of length at least three. Write cₖ(v) for the number of simple k-cycles through v. We have proved equality of c₃, c₄ and c₅ at paired vertices.

## Counting endpoint paths

The following identities hold in an arbitrary regular tournament of order N=2r+1. Every vertex belongs to the same number τ=r(r+1)/2 of triangles. Indeed, a triangle at v uses an edge from an out-neighbor to an in-neighbor. The r out-neighbors have r² outgoing arcs between them and the rest of the tournament, of which r(r−1)/2 have both ends in the out-neighborhood.

Let ρ(v,b) count the triangles containing v and b for b≠v. For an arc between v and b, its two-edge return paths number ρ(v,b), and its two-edge shortcuts number ρ(v,b)−1 by equality of the two outdegrees. We will use

$$\sum_{b\ne v}\rho(v,b)^2.$$

This sum is equal at the paired vertices of a regular double. In fact, their number of common out-neighbors is r−ρ(v,b), also the number of common in-neighbors. Comparing the two rows of S therefore gives 4ρ(v,b)=N+(S²)ᵥᵦ. The diagonal of S² is the constant −2r and its row sums vanish. Squaring the identity and summing over b≠v leaves only constants and the diagonal entry of S⁴, which agrees at the two copies by the previous argument.

Now h₀=2, h₁=2r and h₂=2r². To lengthen an endpoint path, take any next arc and remove extensions revisiting an earlier vertex. Equivalently grow a path starting at v in the tournament and in its converse and add the results. Each rejected extension closes a unique simple suffix cycle, because the previous path was simple.

* At length three only a closing triangle at the root is possible. Thus h₃(v)=r h₂−2τ.
* At length four the suffix can be a four-cycle at the root or a triangle after one prefix edge v → b. For a fixed b, that triangle must avoid v, leaving τ−ρ(v,b) choices. Summing over neighbors in the tournament and its converse visits each b≠v once, and Σᵦρ(v,b)=2τ. Hence h₄(v)=r h₃−2c₄(v)−(N−3)τ.
* At length five a closing five-cycle at the root contributes 2c₅(v) rejections. A four-cycle after one prefix edge contributes Σᵦ≠ᵥ c₄(b)−3c₄(v): each four-cycle through both v and b is excluded once, and each through v has three other vertices.
* For a triangle after a two-edge prefix v → b → c, exclude both prefix vertices. The number of choices equals τ−ρ(c,b)−ρ(c,v) plus the indicator that v,b,c themselves form a triangle. There are 2r² prefixes across the two orientations. Their sum of ρ(c,b) is 2rτ, since for fixed b the relevant incoming or outgoing edges at b meet each triangle there exactly once. Their sum of ρ(c,v) is Σ꜀≠ᵥ(2ρ(c,v)−1)ρ(c,v), by the shortcut and return counts. The indicator sum is 2τ. Thus the triangle rejections also agree at paired vertices.

Subtracting these three length-five rejection totals from r h₄(v) proves equality for h₅. This completes the length-by-length claim.

## A length range growing with the order

Let q be the order of H, so D(H) has degree q and contains q pairs. For ℓ≥3 put e=(ℓ−1)(ℓ−2)/2. If

$$q> e(e+1)/2+\binom{\ell-1}{3},$$

the peak-imbalance inequality holds at length ℓ and every matched reversal strictly decreases the cycle count at length ℓ+3. This sufficient range grows without bound with q.

Write A for the ordinary adjacency matrix of D(H). For a real vector f on its vertices let δ(f) be the maximum absolute difference within a copy pair, and let span(f) be its maximum minus its minimum. In comparing the rows for i₀ and i₁, the contributions at every other index differ by at most δ(f), since the rows select opposite copies there. The two remaining contributions, one for the partner and one for w, differ by at most span(f). These facts also hold in the converse. With P=A/q the averaging matrix,

$$\delta(Pf)\le ((q-1)\delta(f)+\operatorname{span}(f))/q.$$

The span cannot increase under averaging. Hence if δ(f)=0 then δ(Pˢf)≤s span(f)/q. The same conclusion holds for the converse.

There are q^ℓ directed walks of length ℓ starting at each vertex. An equality between positions s,t (0≤s<t≤ℓ) is possible only at gap t−s≥3. There are e possible events. For m=t−s let dₘ be the diagonal of Aᵐ. The vector of walk counts for this event is q^(ℓ−t) Aˢdₘ, by choosing a prefix, a closed walk of length m and an arbitrary suffix. Its entries are at most q^(ℓ−1), since the final step of the closed walk is forced. The two copies have identical dₘ by the closed-walk calculation above. Since span(dₘ)≤q^(m−1), the pair difference for the single-event counts is at most s q^(ℓ−2).

Two distinct equality events constrain the walk count from a fixed start to at most q^(ℓ−2). If their larger indices differ, both steps to those indices are forced. If the larger indices coincide, the two smaller indices must also be equal in vertex value, so the step to the larger of the smaller indices and the step to the common larger index are forced. All remaining steps have at most q choices. The first two inclusion-exclusion bounds now place the simple-path count at each vertex between q^ℓ minus the sum of single-event counts and that same value plus C(e,2)q^(ℓ−2).

Taking differences within a pair bounds the absolute error from the last remainder by C(e,2)q^(ℓ−2), because both remainders lie in the same nonnegative interval. Summing the single-event coefficients s over all admissible s,t gives C(ℓ−1,3). Applying the same argument in the converse and summing gives

$$\sum_i |h_\ell(i_0)-h_\ell(i_1)|
\le 2q^{\ell-1}\left[\binom{\ell-1}{3}+\binom e2\right],\qquad
h_\ell(w)\ge 2q^{\ell-1}(q-e).$$

The displayed order condition makes the first bound strictly smaller than the second, as required.

## All-length finite test

The [C++ checker](double-imbalance.cpp) enumerates H up to isomorphism by single-vertex extension and the repository's canonical adjacency word. In a subset S and endpoint v, the number of directed paths using exactly S and ending at v is one for a singleton and otherwise the sum over predecessor endpoints u beating v on S minus v. Summing by subset size gives column endpoint totals at each length. Repeating on the converse gives the row totals.

For every H the checker tests Σᵢ|hₗ(i₀)−hₗ(i₁)|<hₗ(w) at every length through the Hamilton paths. This certifies strict decrease for every incident orientation of the new base vertex and every feasible cycle length. It also computes the analogous total-path ratio and gap after summing over all lengths. The row and column total for a fixed vertex is at most twice the sum of ordered subsets of the other 16 vertices, so signed 64-bit arithmetic covers all counts through the implemented limit. The exact comparisons between ratios use 128-bit products.

Compile and reproduce the [transcript](double-imbalance.txt) with
```sh
c++ -O3 -std=c++17 double-imbalance.cpp -o imbalance
./imbalance 8 4
```
The fourth and fifth columns give the numerator and denominator of the largest total-path ratio before reduction to lowest terms. A first unequal path length of −1 means paired weights agree at every length for that order. The four-vertex row shows that exact equality at paired vertices can fail at length six. A [separate four-vertex control](double-imbalance-check.py) enumerates the paths directly and recounts every cycle before and after reversal for all 16 extensions of rows (6,12,8,1). Each predicted change agrees by length; the largest total change is −2063. Run `python3 double-imbalance-check.py` to replay. The all-order total-path inequality remains open in this argument.
