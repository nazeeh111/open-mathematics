# Aligning the tail of an earliest cut

The unrestricted order-eight ceiling remains **311**. For profiles with at most 59 stable pairs, the ceiling decreases from 267 to **266**. The other stable-pair budget ceilings agree with the preceding aligned-head replay. [Earlier results](aligned-head.txt) · [Tail-aligned results](aligned-tail.txt)

Let $C$ be an order-eight four-swap cut maximizing the cost of its smaller outward side. Orient the history so this side comes first, with cost $s$ and the other side cost $L\ge s$. In the same orientation choose an earliest four-cut $A$ (minimum head cost $h$). Write $d$ for its tail cost, so $h+d=s+L$. The head of $A$ has the width and coefficient restrictions established in [the balanced-cut proof](balanced-four.md).

## Ordering the cuts

For any two four-cuts, select the earlier of their two incident events for each man, counting equality only once. If a swap of the first cut is earlier on one of its men, it must be earlier on the other as well. Otherwise two members of the second antichain would be comparable through that swap. The selected swaps thus partition the men. They form an antichain. For instance, if a selected swap from the first cut precedes a selected swap from the second, the latter either belongs to the first cut or precedes a first-cut swap on one of its men. Both possibilities contradict the first antichain. This constructs a four-cut weakly preceding both on every man's rotation chain.

If one cut weakly precedes a different cut in this sense, its entire head lies in the other's head, as does every earlier marked event that changes. The head cost strictly increases. Applying the preceding construction to $A$ and $C$ therefore gives $A$ itself. In particular $A$ weakly precedes $C$ and $h\le s$.

Suppose $r$ marks differ. A single changed mark is impossible: three shared swaps fix the supports on six men and six women, so a further swap on the same remaining two men and women would revisit a partner. The shift $s-h$ counts the $r$ changed marks of $A$ and all intermediate exchanges. Shared swaps do not take part in these exchanges. All other men and women remain in the changed submarket. Thus $s-h=2r$ plus the sum of the intermediate cycle lengths, each at least two. For $r=2$, relabel the four changed people's partners immediately after $A$ as the identity. Their marked counterparts and their current partners are used. Try every fresh cyclic exchange, testing each prefix for two fresh terminal swaps on all four men. The attainable shifts are 4 and 8. The replay finds respectively two and six choices of prefix and terminal pairing. These facts exclude shifts 1, 2, 3, 5 and 7 in every case.

At shift four two marks change with no intervening exchange. The two new swaps both connect the same pair of old units, are disjoint, and are initially available in the outward tail. Their two-unit coefficient is at least three. At shift six the four-man calculation rules out two changed marks. Three marks change with no intervening exchange. Each new swap joins distinct units, since an immediate within-unit swap would return both men to their former partners. A loopless degree-two multigraph on these three units is a triangle. Thus the three pair coefficients on some triple are positive.

## Transferring a tail bound

Any internal four-cut of $A$'s tail has global head cost at least $h+8$. All four marks of $A$ precede members of this new cut: each shares a man with a later swap. All of $A$'s head is therefore also in the new head. If $h+8>s$, the new cut's tail cannot cost more than $s$ by the maximal balance of $C$. This remains true in the full-live suffix of any downset prefix, whose earlier events precede the internal four-cut. Accordingly both the full tail and that suffix may be bounded with the established conditional table for tails at most $s$. This argument includes profiles with $h<s$.

There is also a local version. An antichain of $k$ swaps on $k$ marked units of the outward tail can be extended to a global four-cut by adjoining the unselected marked swaps. The new head contains the original $h$ units of cost and the $k$ replaced marks, so its cost is at least $h+2k$. A tail event outside those $k$ units' causal downset lies beyond a complementary mark. The cost and width filters from the balanced-cut proof therefore transfer when $h+2k>s$. In particular, at shift four the three-unit filter applies; at shift six only the full tail restriction follows from these inequalities. At shift zero $A=C$ and all usual most-balanced filters apply.

For each fixed $s$ the driver bounds the score by the smaller of the most-balanced score and the largest compatible earliest score over $h\le s$. Shifts of at least eight use the ordinary earliest score. Shifts 0, 4 and 6 use the transferred bounds and the respective coefficient tests. Impossible shifts contribute no score. Each join retains the original directions of the two coefficient vectors, their individual budgets, and the inherited-factor capacity and opposite-cell restrictions. The degree bound and the width-at-most-three case enter independently.

## Replay

Build the [joint-cut prerequisites](joint-cut.md), then run from the problem folder with Python 3.10 or later.

```sh
python3 aligned-tail.py > aligned-tail-replay.local
diff -u aligned-tail.txt aligned-tail-replay.local
```

An independent enumeration constructs the swap posets of all contiguous history windows in 30 symmetry-reduced XOR schedules. It checks the meet ordering, forbidden gaps, and inherited tail inequality on 19,976 most-balanced orientations across 9,062 windows having four-cuts. These finite examples exercise the implementation; the coverage argument above supplies the general proof. Run `python3 aligned-tail-check.py` for the direct check. [Check output](aligned-tail-check.txt)

[Recorded budget-by-budget calculation](aligned-tail.txt).

For an SMT search, `python3 aligned-tail.py --splits` appends the retained smaller and larger side costs and their upper bounds for a most-balanced cut. `python3 aligned-tail-smt.py aligned-tail-splits.txt` exports those triples grouped by the exact number of stable pairs. Empty lists exclude an excess witness at that budget. The integer costs count male participations. The two sides together cost $E-16$. At exact stable-pair counts 60 through 64 the check retains respectively 4, 4, 7, 8 and 11 splits. These 34 splits and their upper bounds agree with the aligned-head report. The two aligned-tail replays agree byte for byte on all budget rows. [Retained split list](aligned-tail-splits.json)
