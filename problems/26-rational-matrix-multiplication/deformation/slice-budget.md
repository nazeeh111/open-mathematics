# Five products must leave the span of two generic DPS copies

For two generically placed copies of the rational DPS scheme, let $S$ be the combined span of their 96 paired input forms. Any exact rational algorithm of length at most 47 needs **at least five nonzero paired forms outside $S$**. If exactly five leave, their images in the quotient by $S$ are all proportional. This gives a necessary condition on an unrestricted candidate relative to these copies. The existence of such a candidate remains open.

## Counting supported output slices

Use the notation of the [two-copy span proof](mixed-pools.md). If a single source omits the subset $J$ of its 48 slots, the supported target slices have dimension $16-\operatorname{rank}(J)$, with rank taken on the omitted output matrices. The 48 output vectors partition into three bases. For a set of rational rank $r$, either each basis contains at most $r-1$ of its members, giving $|J|\le3(r-1)$, or $J$ contains an entire basis of its span drawn from one of the three bases. In the latter case count how many of the 48 outputs can lie in that coordinate subspace. Reduce modulo 101, where all three bases retain full rank. Every rationally supported vector is still supported there after reduction. Subset summation of the support counts covers all $2^{16}$ choices in each basis.

For $r\le4$ we obtain a second upper bound. Reduce the primitive integer output vectors modulo three. A rank-$r$ rational set reduces to rank at most $r$. Its reduced span has a basis among the reduced vectors, so enumerating independent subsets through size four finds an upper bound on its number of slots. The maxima for dimensions zero through four are respectively $0,1,2,4,8$. Both tested seeds give the same counts. [C++ enumeration](small_flats.cpp) · [Exact support calculation](slice_budget.py)

These two bounds give lower bounds $w(t)$ on the number of slots supporting $t$ target dimensions. The quotient spans of the two sources are independent, so $t$ dimensions supported in their combined selection require at least $\min_{a+b=t}(w(a)+w(b))$ slots. If the two contributions overlap in the target, their dimensions sum to at least $t$, and monotonicity gives the same conclusion. For $t=12,13,14,15,16$ the resulting lower bounds are respectively **40, 44, 46, 47, 48**. [Full table](slice-budget.txt)

## Projecting the outside products

Discard zero terms. Write $k$ for the number of terms outside $S$ and $d$ for the dimension of their projected paired span. The projected target vanishes. If the projected pairs are columns of $P$ and the corresponding output vectors are rows of $C$, then $PC=0$. Hence $\operatorname{rank}(C)\le k-d$. At least $16-k+d$ independent output functionals annihilate every outside term. Their target slices must be supported by the remaining at most $47-k$ pairs. Every rank-one pair inside $S$ is one of the supplied 96, by the earlier quadratic-minor certificate.

The certified table makes each of $k=0,1,2,3,4$ impossible. For $k>0$, use $d\ge1$. At $k=4$ at least 13 slice dimensions would have to fit in 43 slots, and they require 44. For $k=5$ and $d\ge2$ the same 13 dimensions would have to fit in 42 slots. Thus five outside terms require $d=1$. Their output vectors must then span exactly four dimensions, since output rank at most three would again leave 13 dimensions for 42 slots. The table sets no contradiction for four independent outside outputs and 12 surviving slice dimensions.

Run from this folder with a C++17 compiler and Python 3.

```sh
c++ -O3 -std=c++17 small_flats.cpp -o small_flats.local
python3 slice_budget.py ./small_flats.local
```
