# Testing a common rank order in cyclic substitutions

Replace every vertex of a cyclic Cayley tournament Q of odd order q by an increasing transitive chain of the same size m. Orient all cross-edges by Q. Let W consist of the arcs with nonnegative change upon reversal, counting all simple directed cycles. This family admits an exact test of acyclicity that only compares endpoints of equal rank in different chains.

Indeed, suppose the step d gives a nonnegative change between two rank-r vertices. Translating the two blocks repeatedly by d gives a directed cycle in W of length q/gcd(q,d), with every vertex at rank r. Conversely, suppose every equal-rank cross-edge has strictly negative change. The [boundary monotonicity argument](transitive-substitution.md) shows that moving the tail of a cross-edge later in its chain can only decrease its reversal change. Hence every cross-edge from rank r to rank s with r ≥ s has change bounded above by the equal-rank s change for those two blocks, and strictly decreases. Every internal arc points to a later rank by construction. All arcs of W therefore strictly increase rank, proving acyclicity. This equivalence concerns the order criterion. A nonnegative step alone would still leave other reversals to inspect for the original conjecture.

## Counting paths at prescribed ranks

Compress a simple path to its sequence of maximal runs in individual chains. Its word of block labels is a directed walk of Q starting at block 0 and visiting each block at most m times. On a block visited k times, each used vertex belongs to one of k ordered nonempty increasing runs. Vertices can be unused. The assignment determines all k runs, and every such assignment gives a simple realization of that part of the word. Consequently the factor for an unrestricted block is

$$F(k)=\sum_{j=0}^k(-1)^{k-j}{k\choose j}(j+1)^m.$$

For a fixed first vertex of zero-based rank r, the first run already contains this vertex. Of the remaining k−1 runs choose j eligible runs in inclusion-exclusion. A vertex before rank r can enter one of the j runs or remain unused; a vertex after rank r has the additional option of entering the first run. The number of assignments is

$$L(k,r)=\sum_{j=0}^{k-1}(-1)^{k-1-j}{k-1\choose j}(j+1)^r(j+2)^{m-1-r}.$$

Reversing the chain order and the run sequence shows that the corresponding final rank factor is L(k,m−1−r).

For each multiplicity vector c and final block v, sum the number of block words by deleting v and trying each predecessor w whose step to v is allowed. The initialization is the singleton word 0. Multiplying by the F-factors for all blocks except the initial and final block gives the coefficient for pinned endpoint multiplicities. Multiply by the first and last factors to get Pᵣ(d), counting all nonempty simple paths from (0,r) to (d,r). The reversal at step d creates Pᵣ(d)−1 cycles, since the direct edge must be excluded. It destroys Pᵣ(−d) cycles by translation. Each count fixes the distinguished arc, so the convention counts a cycle up to rotation once.

The [Python driver](tied-ranks.py) selects one step set per orbit under multiplication by units modulo q, and tests every allowed step and rank. The [C++ kernel](tied-ranks.cpp) encodes c in radix m+1 and accumulates the coefficients modulo a succession of distinct primes. The driver checks primality and uses only primes that do not divide any F(k), so factors can be divided out in the kernel. A simple path with distinct endpoints has at most an ordered subset of the other qm−2 vertices for its interior. Its count is bounded by e(qm−2)!, so reconstruction modulo a product exceeding twice (3(qm−2)!+1) determines the signed change exactly. For small cases the driver also compares all changes with its unbounded-integer word enumeration and, through order 12, with direct path enumeration in the expanded tournament.

The [transcript](tied-ranks.txt) lists each tested pair (q,m), the number of quotient step-set representatives, the number of tied-rank comparisons and their maximum signed change. A negative maximum certifies the stronger acyclicity statement for every tested model at that pair. The finite test supplies no order-independent sign bound.

```sh
c++ -O3 -std=c++17 tied-ranks.cpp -o tied-ranks.local
python3 tied-ranks.py sweep > tied-ranks-replay.local
diff -u tied-ranks.txt tied-ranks-replay.local
```

## Boundary ranks for three cyclic blocks of every common size

For the directed triangle quotient and arbitrary chain size m, reversing a cross-edge between the two first vertices of their respective chains strictly decreases the total. The same holds for two last vertices. These are the two extreme *matched* ranks.

Put Eₖ = F(m,k) and Xₖ = F(m−1,k), using F(t,k) for the unrestricted chain assignment count on t vertices. Let Xₖ = 0 outside its support. Then Eₖ = (k+1)Xₖ + kXₖ₋₁. Inserting the new vertex into an existing assignment either leaves it unused, adds it to an existing named run, or makes it the sole vertex in one of k named runs. For k+1 runs with the least vertex pinned first in the first run, the count is Xₖ + Xₖ₊₁: after deleting that vertex the first run may be empty or nonempty. With the least vertex pinned last in the last run the count is Xₖ, since the last run must be a singleton. For the greatest rank the two counts interchange.

Let Dₖ = Xₖ(Xₖ+Xₖ₊₁). A block word for a forward path between the selected endpoints takes k runs in the third chain and k+1 in each endpoint chain. A return path takes k+1 runs in all three chains. Thus the reversal change is S−1 where

$$S=\sum_{k\ge0}D_k(E_k-E_{k+1})
=\sum_{k\ge0}D_k\bigl(kX_{k-1}-(k+2)X_{k+1}\bigr).$$

After shifting the term with Xₖ₋₁ and collecting terms, this is

$$S=\sum_{k\ge0}\bigl((k+1)X_kX_{k+1}X_{k+2}-(k+2)X_k^2X_{k+1}-X_kX_{k+1}^2\bigr).$$

The sequence X is log-concave. To verify this, start with F(0,0) = 1 and zeros elsewhere. In passing from one row to the next, first multiply entry k by k+1, then add that new entry to its predecessor. The first operation preserves log-concavity. For a log-concave row y of nonnegative entries with contiguous support, the second operation preserves it as well: in expanding the log-concavity difference for yₖ + yₖ₋₁ one obtains the sum of the differences at k and k−1 for y, together with yₖyₖ₋₁−yₖ₊₁yₖ₋₂. This last quantity is nonnegative by the monotonicity of successive ratios within the support. Terms outside the support are zero.

For successive nonnegative entries a,b,c of X, the inequality b² ≥ ac gives

$$a^2b+2b^2c\ \ge\ 3(a^2b^5c^2)^{1/3}\ \ge\ 3abc.$$

Write fₖ = Xₖ²Xₖ₊₁. The positive term in the expression for S is therefore at most (k+1)(fₖ+2fₖ₊₁)/3. On summing, the coefficient on fₖ from this bound is k+1/3. Subtraction gives S ≤ −(5/3)∑fₖ − ∑XₖXₖ₊₁² ≤ 0. Hence the signed change S−1 is strictly negative, including at m = 1. This argument leaves the intermediate ranks as well as larger quotients outside its scope.
