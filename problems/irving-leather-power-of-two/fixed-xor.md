# Eight fixed XOR rankings on one shore

**With eight men each ranking women by increasing bitwise XOR of their two labels, the maximum is 268 over every choice of the eight women's complete strict rankings.** Labels run from 0 to 7. The [canonical profile and its stable matchings](schedules/best.json) attain 268. The upper bound below ranges over all strict preference lists for the women.

## From arbitrary women's lists to exchange paths

Fix any women's profile. By the rotation representation of stable marriage, the stable matchings correspond bijectively to the order ideals of its rotation poset, and a maximal chain of rotation eliminations contains each rotation once. Each elimination moves a single cycle of men to strictly worse partners. Rotations sharing a man must occur in the same relative order in every elimination chain because that man's successive partners strictly worsen and each rotation specifies his old and new partner. Consequently the poset generated just by overlaps of men along such a path has at least as many ideals as the full rotation poset. See [Irving and Leather](https://doi.org/10.1137/0215048) and [Irving, §2](https://www.dcs.gla.ac.uk/~rwi/me_stable.pdf).

The identity matching assigns every man his most preferred woman and is stable for all women's lists. Thus the rotation chain starts at the identity. From any terminal matching p one may extend the path to the bijection that assigns man i his least preferred woman i XOR 7. Decompose the relative permutation into nontrivial cycles and move their participants one cycle at a time. Every moving man strictly worsens. Extension cannot decrease the overlap-poset ideal count since each old ideal remains an ideal when the new events are omitted. These extra exchanges serve only in the bound. Hence it suffices to bound ideal counts along all paths of strictly worsening cycle exchanges from the identity to the common worst bijection.

## Counting ideals along a path

An event is an exchanged cycle with support X. On a fixed prefix of a path, let B(S) count ideals whose omitted events all have their supports contained in S. The empty prefix has B(S)=1. Appending X gives the linear update

$$ (L_XB)(S)=B(S\setminus X)+{\boldsymbol 1}_{X\subseteq S}B(S). $$

An ideal including the new event must include every old event that meets X. Its omitted supports therefore lie in S minus X. All indirect predecessors are included as well because the old choice is an ideal. Omitting the new event requires X to lie in S and leaves the old ideal otherwise unrestricted. The answer for a completed path is B evaluated at the full set of eight men.

## Exhaustive upper bound

The [exchange graph](fixed-xor-graph.hpp) has all 40,320 bijections as vertices and all 11,261,952 strictly worsening single-cycle exchanges as edges. From a state p, a cycle may send i to the current partner of j exactly when i XOR p(j) exceeds i XOR p(i). Enumerating directed simple cycles in this allowed-owner graph, starting at their least label, lists every exchange once. The sum of men's partner ranks strictly increases, giving a topological order.

First compute a coordinatewise envelope U(p) on all prefixes reaching each matching. Start with the all-ones vector at the identity. For each incoming edge (p,X,q), maximize each coordinate of U(q) against L_X U(p). Nonnegativity ensures that U(q) bounds every prefix entering q. The [envelope calculation](fixed-xor-envelope.cpp) gives 520 at the final state. Different coordinates can come from different paths.

The [exact search](fixed-xor-exact.cpp) starts at the common worst bijection, with the linear functional λ supported by unit weight at the full set. A fixed suffix acts on each prefix via λ·B. For each possible previous edge (p,X,q), its prefix contribution is bounded by λ·L_X U(p). Discard that edge when this upper bound is at most the known attainable 268. For each surviving edge move back to p with weights L_Xᵀλ. Explicitly, weight λ(S) contributes to the coordinate S minus X and, when X is contained in S, also to S. Memoizing identical pairs (p,λ) preserves the answer for all suffixes reaching that pair. Predecessors are enumerated by mapping every woman's label w to w XOR 7. This reverses all male rankings, so outgoing edges at the transformed matching correspond bijectively to incoming edges at the original matching, with the same supports.

The [recorded exact run](fixed-xor-exact.txt) expanded 5,175 distinct states of this backward search and tested 10,891,660 predecessor edges. It found no path whose overlap poset has more than 268 ideals. The rotation argument then bounds the actual number of stable matchings of every women's profile by 268.

From this directory reproduce both runs with

```sh
c++ -O3 -std=c++17 fixed-xor-envelope.cpp -o fixed-xor-envelope.local
./fixed-xor-envelope.local > fixed-xor-envelope-replay.local
cmp fixed-xor-envelope.txt fixed-xor-envelope-replay.local
c++ -O3 -std=c++17 fixed-xor-exact.cpp -o fixed-xor-exact.local
./fixed-xor-exact.local > fixed-xor-exact-replay.local
cmp fixed-xor-exact.txt fixed-xor-exact-replay.local
```
