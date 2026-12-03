# A counterexample at order eight would have normalized width four

Every order-eight profile whose **normalized** rotation poset has width at most three has at most **268 stable matchings**. Consequently any profile exceeding 268 has normalized width exactly four. Its normalization has the same stable pairs and at least as many stable matchings. This result allows up to all 28 rotations.

Use the rotation and chain-cover definitions in the [unrestricted upper-bound proof](sparse-upper.md). The finite search here has two additional constraints. The underlying order is the normalized shared-men order. [Ghorbani and Mnich, Proposition 2.5 and Lemma 3.2](https://arxiv.org/html/2611.06494v1).

## Incomparable convex hulls

For any contiguous segment of a chain, its convex hull in the full poset is the interval from its first to its last rotation. If two segments are mutually incomparable element by element, then the full hulls are mutually incomparable: any comparison between the hulls would put one segment's first rotation below the other's last. The hulls use disjoint men and women. Their union is order-convex, so a linear extension can perform them in a single segment, with each hull circulating its own current women. This gives the men-count restriction even when the chosen chain segments omit an entire chain of the cover. The program therefore examines patterns on two as well as three chains.

A chain segment of six rotations requires at least five men in its hull. On four men the cost is at most twelve, so six rotations would all have length two and there could be no additional rotation in the hull. Consecutive rotations in this chain are covers in the whole poset. They must share a man, since a longer path of shared-man precedence relations would supply another rotation strictly between them. Starting from the identity, enumerate all cycles of length two through four, requiring successive cycles to share a man and forbidding partner revisits. The counts of prefixes from length zero through six are $1,20,182,582,408,48,0$. In particular the required chain of six cannot occur. This computation also permits longer cycles and therefore covers the all-swap case. Together with the earlier men-count bounds this forbids, among others, two incomparable segments of lengths six and three, requiring at least $5+4$ men.

## Counting through a fixed rotation

Choose a rotation $x$ in any one chain of the cover. The rotations incomparable with $x$ form a subposet on at most six men. A linear extension may first eliminate its predecessors and $x$, then all its incomparable rotations. The participants in $x$ retain their partners throughout this segment. The incomparable subposet is convex, hence preserves covers of its intervals in the normalized shared-men order. Its members lie on the other two chains, in segments of lengths $u,v$ with $u+v\le15$ by the six-man participation budget. Every antichain containing $x$ corresponds to an antichain in this subposet.

In the $u$-by-$v$ matrix marking incomparable pairs between these two chains, the marked cells in each row and each column form an interval. A row contains at most five marked cells: six consecutive cells would give incomparable segments of lengths one and six on six men, requiring at least seven. Adjacent rows overlap in at most two columns because segments of lengths two and three require at least $3+4$ men. By column contiguity, the total number of marked cells is the number of nonempty columns plus the sum of the overlaps of consecutive rows. Using the same argument with rows and columns exchanged gives the following upper bound for antichains in the subposet:
$$
1+u+v+\min\{uv,5u,5v,v+2\max(0,u-1),u+2\max(0,v-1)\}.
$$

At a search node let $b,d$ count the elements of each other chain still allowed to be incomparable with $x$. Precompute the largest value of this formula for $0\le u\le b$, $0\le v\le d$, $u+v\le15$. It bounds how many of the surviving candidate tuples containing $x$ can remain in any realization. For different $x$ in the same chain those tuple sets are disjoint. The program subtracts their excesses from the surviving tuple count. Applying the test separately to each of the three chains preserves an upper bound.

## Verification

The program exhausts every sorted positive chain-length triple of sum at most 28 whose unconstrained tuple count exceeds 268. The remaining products already suffice. As in the baseline search it branches over all possible directions that can break a forbidden box, updating the transitive closure and the surviving antichains. The new box and fibre tests suffice for every triple. The Python driver first independently checks the shared-man four-person prefix counts used above. Run from this folder with Python 3.10 or later and a C++17 compiler.

```sh
c++ -O3 -std=c++17 sparse-width3.cpp -o sparse-width3.local
python3 sparse-width3.py > sparse-width3-replay.local
diff -u sparse-width3.txt sparse-width3-replay.local
```

[Recorded replay](sparse-width3.txt). The width-four case remains essential to the unrestricted conjecture.

A second run lowers the ceiling to **252**. With `python3 sparse-width3.py 252`, all 390 sorted triples requiring a comparison search close. The remaining triples already have product at most 252. Thus every normalized profile attaining the known lower bound 268 has width four. [Replay at 252](sparse-width3-252.txt).

For the single chain-length triple (9,9,10), the tighter threshold 232 also closes, after 127,512,571 search nodes (`./sparse-width3.local 232 9 9 10`). The 252 bound above covers every triple.
