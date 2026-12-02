# An asynchronous four-swap cut at order eight

Suppose a complete strict profile on eight men and eight women has four pairwise incomparable length-two rotations. They partition the men into four pairs. Form the graph on men in which two men are adjacent if they move together in a rotation strictly below one of the four marked rotations. Form a second graph using rotations strictly above them. **If every connected component of each graph has at most six men, the profile has at most 268 stable matchings.** The direct four-person calculation below establishes the first case. The five-person extension and the [six-person continuation bound](cut-six.md) finish the stated result. The canonical XOR profile attains the bound by cutting at its fourth transition. The block partitions may differ between the graphs. The hypothesis allows asynchronous rotations, cycles of every feasible length in a block, and participants who visit only some partners.

## Reducing a cut to sixteen boundary values

Use a maximal chain of the rotation poset. Every unmarked rotation shares a man with a marked rotation, so it is comparable with at least one. It cannot be both below and above marked rotations, since these are an antichain. We can therefore list the chain in three segments, first the lower rotations, then the four marked swaps in any order, then the upper rotations. The poset of all rotations has one ideal per stable matching. In particular, whenever two rotations share a man, selecting the later requires selecting the earlier. These facts hold for the unrestricted complete strict model. [Irving and Leather](https://doi.org/10.1137/0215048) and [Ghorbani and Mnich, §§2–3](https://arxiv.org/html/2611.06494v1)

Label the men so the marked pairs are 01, 23, 45 and 67. An ideal selects some subset $T$ of the four swaps. In the lower history run backwards, omitted rotations form an ideal for the reversed shared-men constraints, all supported on the men of the complementary pairs. Indeed a lower rotation involving a man in a selected pair necessarily precedes that pair's swap. In the upper history, selected rotations form an ideal supported on the men of $T$ by the dual argument. Recording these two ideals and $T$ determines the original ideal. For either history write $H(U)$ for the number of shared-men ideals supported on the men of the pairs in $U$. We obtain
$$
\#\{\text{stable matchings}\}\le\sum_{T\subseteq\{0,1,2,3\}}H_-(T^c) H_+(T).
$$
Keeping only shared-men constraints makes this an upper bound even if the full poset imposes more comparisons.

Each history is now directed outward from the marked swaps. Relabel women separately in each history so its starting matching is the identity. A man cannot subsequently receive the starting woman of his marked partner. That pair of agents have already met on the opposite side of the marked transition. The same restriction holds when reading the lower history backwards, since neither direction permits returning to a departed partner.

All exchanges stay within male components. The women initially matched to one component therefore stay with that component. We may coarsen components into any blocks of size at most four and find the possible $H$ within each block independently. The boundary function of the full history is the product of the block functions, since the retained shared-men order has no comparisons between blocks.

## Finite calculation

Every partition of eight with parts at most four coarsens to $4+4$ or $3+3+2$. If a four occurs, take it as one block. If two threes occur, merge the remaining two men. With one three and no four, a singleton is available unless the remaining five can be partitioned entirely into twos, which is impossible. With only ones and twos, a subset sums to four. The program enumerates all 35 labeled partitions of the first kind and 280 of the second.

For each block it starts at the identity and tries every single cyclic exchange, rejecting all previously encountered pairs and all forbidden partners described above. Every prefix is eligible, so the calculation allows lower and upper histories of different lengths. At each prefix it enumerates all subsets of its rotations and rejects any violating an earlier-to-later shared-man constraint. For each ideal it accumulates the union of male supports. Summing its histogram over submasks gives $H(U)$ for every allowed set. A four-person history has at most six rotations, so at most 64 masks are needed per prefix.

At each stage a table bounded entrywise by another table can be discarded, since every factor is nonnegative. After restricting to the sixteen unions of marked pairs and multiplying block tables, the program obtains 210 distinct candidate products, of which 75 are undominated. The largest complementary sum over all ordered pairs of undominated products is **268**. The two sides are allowed independent histories, so additional partner-repeat or precedence restrictions across them can only reduce this bound.

Run `python3 cut-four-blocks.py` in the problem folder. The separate direct blocking-pair certificate in [schedules/best.json](schedules/best.json) supplies the matching lower bound. The proof gives no reduction from an arbitrary order-eight profile to one with this cut.

## Extension to five-person components

The same **sharp upper bound of 268** holds if components on both sides have size at most *five*. Any such partition coarsens to $5+3$ or $4+4$. If a five occurs, its complement has size three. In the earlier proof, $3+3+2$ coarsens to $5+3$.

A five-person block contains either one or two intact marked pairs. Relabel to put its intact pairs before the single members of distinct remaining pairs. The C++ enumerator computes boundary functions on these paired units. It updates the actual list of local ideals as each event is appended. The old ideals persist. An ideal can include the new event precisely when it includes every earlier event sharing a man with it, in which case its support gains the units of the new event. An old prefix's table is dominated by any extension, so only terminal prefixes need to contribute to the frontier.

The enumerator skips an appended event if it can commute past a contiguous suffix of disjoint events and move to the left of an event with a larger index. Such exchanges preserve everyone's partner history, the shared-men order, and the boundary table. The lexicographically first ordering in each commutation class and all its prefixes survive. If a kept prefix has a kept extension, its table is bounded by that extension. This proves that terminal tables suffice even with the ordering check.

For one intact pair the search visits 236,342 prefixes and keeps 21 undominated labeled boundary tables. For two intact pairs it visits 21,877 prefixes and keeps four tables. Across the 91 block partitions of types $4+4$ and $5+3$, there are 354 distinct product tables after local domination, with 147 undominated. Their largest complementary sum is 268. Reproduce from this folder with

```sh
c++ -O3 -std=c++17 cut-block.cpp -o cut-block.local
python3 cut-extensions.py 5
```

## Six-person components

Every partition with maximum part six coarsens to $4+4$, $5+3$ or $6+2$. For a six-person block there are too many full histories for the preceding direct replay. We retain the events that influence a proper boundary coordinate and use a weighted frontier and fresh-permutation bound for all possible continuations. The proof, state definitions and implementation are in the [six-person calculation](cut-six.md).

Run `python3 cut-extensions.py 6` after compiling the C++ source above. The two six-person cases visit 153 and 52,274 proper prefixes for respectively three and two intact marked pairs. They return four and 33 undominated local upper tables. The replay combines 119 labeled partitions, 530 distinct product tables and 251 undominated products. The largest complementary sum is **268**. [Recorded output](cut-six.txt)

The resulting obstruction applies to every complete strict profile. If an order-eight counterexample has rotation-poset width four, then every antichain of four consists of swaps covering all eight men and every such cut must have at least seven men in one connected component on at least one side. Profiles of width at most three require a separate upper bound.
