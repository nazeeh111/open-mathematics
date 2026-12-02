# Eight-person blocks with arbitrary paired transitions

The restricted maximum in [the recursive theorem](recursive.md) is still a_k if any blocks of size eight are replaced by arbitrary Latin schedules in which each of the seven transitions consists of four disjoint swaps. For example, order the eight XOR rounds by the shifts 0, 1, 2, 4, 3, 5, 6, 7. Every transition pairs men. The first four matchings connect the entire bipartite graph because 1, 2 and 4 generate the binary triples, so they cannot lie within two diagonal quadrants.

## Finite boundary calculation

Relabel women to make the initial matching the identity, and simultaneously relabel both sides to make the first transition swap 01, 23, 45, 67. Generate all 105 perfect pairings of eight men for every later transition. Reject a transition as soon as a man would revisit a woman. The surviving paths through all seven transitions are exactly the normalized schedules under consideration. For each path, compute the number of nested choices starting with a specified union of first pairs by a backward transfer over the 16 unions at each layer. Summing over starts contained in a given set gives its boundary function.

In detail, let T be the subset of the four first pairs wholly contained in S. The boundary is a function H(T) of T alone. Every first pair can be selected on its own and then stopped. When only that pair is available, its men cannot make any subsequent exchange: repeating the pair would revisit partners. Hence H(empty)=1 and H(singleton)=2. For the canonical boundary on this pair set the values on two pairs are 10 when they form a quartet, 4 otherwise. The values on three and four pairs are 20 and 268.

There are three ways j to split the four pairs into two quartets, written U_j and V_j on the pair set. Let

    d_j = max(0, H(U_j)-4, H(V_j)-4).

The [exhaustive calculation](schedules/paired.cpp) found H(full) ≤ 268, H(T) ≤ 20 for every triple, and sum_j d_j ≤ 6 on all 24,576 finished paths. All three bounds attain equality somewhere. Set weights λ_j ≥ d_j/6 summing to 1 by allocating any surplus arbitrarily. Then H is pointwise at most the convex combination of the three canonical boundary functions with these weights. On a two-pair subset in split j the combination is 4+6λ_j; all other subset sizes have constant canonical values. The reversed schedule is again a schedule of the same type. Although the finite program also checks layerwise weak majorization, only the convex bound is needed here.

## Propagating the bound

In the recursive proof replace the single canonical boundary majorant by a convex combination of permuted canonical boundaries. Proper-set counts multiply across the early children whenever a middle transition needs full support. For this assertion above an exceptional size-eight leaf one needs a little more care: a paired leaf's last man might have smaller backward support. In fact his backward support is full. He has visited all eight women, and each of these women's initial owners must be in that support, by tracing ownership backward through the exchanges. The same reasoning applies to the end of every full Latin schedule, with arbitrary cycle lengths. This justifies the proper-set factorization above the exceptional leaves.

Independently sampling the two early hierarchies and adjoining them under one root supplies a convex majorant on every proper set. For the full-set bound expand the product of the four child majorants, with each sampled independently. Each summand is a four-canonical-block expression already bounded by a_k. The upper bound on the full set therefore holds for the same convex combination as on proper sets. The canonical example still attains equality.

The program also directly counts all nested choices on each finished path, with maximum 268 and 384 maximizing paths in this normalization. Run from the schedules directory:

```sh
c++ -std=c++17 -O3 paired.cpp -o paired.local
./paired.local | diff - paired.txt
```

[Recorded output](schedules/paired.txt) · [Explicit complete rankings and all 268 matchings of a maximizing instance](schedules/best.json)
