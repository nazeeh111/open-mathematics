# A quadratic algorithm when the hinge directions force both strip orders

**Theorem.** Consider the fully labeled three-row grid in the [static layer-order model](README.md#the-layer-order-model). Suppose the directed hinges of each of the upper and lower two-row strips have a unique topological order. On this input class a valid full stack can be recognized and constructed in $O(n^2)$ time and space on a word RAM. Membership in the class is testable in linear time.

The substantive step is a merge theorem for two *prescribed* valid strip orders. Suppose their middle-row subsequences agree. The $n$ middle cells partition the stack into $n+1$ gaps, including the two ends. In each gap, suppose the upper cells, in their prescribed order, traverse an interval of input columns in unit steps in one direction. Make the same assumption for the lower cells. The interval may be empty or a singleton. These data admit a quadratic-time merge algorithm.

To deduce the input-class theorem, compute the unique topological order in each strip by checking that there is one available source at every step. Check each order for same-side crossings and check that both middle subsequences agree. Consecutive vertices in a unique topological order are joined by a directed edge; otherwise they could be exchanged. Hence consecutive outer cells in one gap are adjacent along their row. Their distinct column indices form the required monotone interval. Every possible full stack restricts to the prescribed orders, so the merge decision suffices.

## Separating the choices

Only a hinge along the upper row and a hinge along the lower row, between columns of the same parity, can produce a crossing missing from both strips. Call an outer-row hinge *internal* if both endpoints lie in one middle gap and a *bridge* otherwise. In one gap, any cell incident to a bridge is an endpoint of its row's column interval. There are therefore at most four such cells. The state of a gap is the relative order of these cells. Try all at most $4!$ states; the internal cells' positions will be determined by a lattice-path test.

Consider each pair of same-side hinges, one from each outer row.

1. Two internal hinges in distinct gaps cannot cross. Two in the same gap are handled by the lattice-path test below.
2. For an internal hinge and a bridge, a crossing is possible only if a bridge endpoint lies in the internal hinge's gap. In that case the crossing is exactly the placement of that endpoint between the internal hinge's endpoints. These endpoints are consecutive in their own chain. Record the single prohibited count of opposite-row cells already emitted when placing the bridge endpoint.
3. For two bridges, the order of endpoints in different gaps is determined. With no common gap, check the crossing immediately. With one common gap, remove the states there which cross. With two common gaps, record whichever state pairs would cross as incompatible. Conjoin all such constraints on each pair of gaps.

## Constructing a local interleaving

Write $T_1,\ldots,T_p$ and $B_1,\ldots,B_q$ for the two chains in a gap. Trace their interleaving on the lattice of consumed counts $(i,j)$, recording the chain used on the last step. From each reachable state try each available next cell. Enforce the prohibited counts from case 2 and the guessed relative order of bridge endpoints when emitting them. A cell can be emitted only after all earlier bridge endpoints in its guessed order have appeared.

There is exactly one additional restriction. For $0<i<p$ and $0<j<q$, if the hinges $T_iT_{i+1}$ and $B_jB_{j+1}$ have the same side, **forbid turning at $(i,j)$**. Indeed, arriving on a bottom step and leaving on a top step gives $T_i<B_j<T_{i+1}<B_{j+1}$. The opposite turn gives the other alternation. Conversely, in the first alternation the step placing $B_j$ is followed immediately by the step placing $T_{i+1}$: neither chain can place another cell between them. The converse for the second alternation follows by exchanging the two chains. This characterizes every crossing in case 1, including inputs where the numeric column indices decrease along a chain. Empty chains and exterior gaps use the same boundary states. Save a successful interleaving for each locally feasible state.

## Joining the gaps

In original column order, the upper row is partitioned into disjoint column intervals, each belonging to a different middle gap. Upper bridges join successive intervals in that order. Thus the graph on gaps whose edges are upper bridges is a path on the occupied gaps, with other vertices isolated. Every two-gap compatibility constraint from case 3 uses an upper bridge between precisely those gaps. Its constraint graph is a subgraph of that path. On each path component, retain each state of the next vertex which has a compatible retained predecessor. Backtrack to choose the states, then insert the saved interleavings between successive middle cells. A missing feasible state on any component certifies failure.

Every full merging order supplies states passing these checks. Conversely the constructed full order extends both strip witnesses, and cases 1–3 rule out every remaining crossing. This proves correctness. There are $O(n^2)$ hinge pairs and constantly many state pairs at their endpoints. The sum of local lattice sizes is $\sum_g(p_g+1)(q_g+1)=O(n^2)$, since the chain lengths each sum to $n$. A transition checks at most four earlier bridge endpoints and one prohibited-count flag. Direct arrays of flags give the word-RAM bound; the reference Python code uses integer-indexed tuples and sets. The path computation is linear in the number of gaps.

## Computational check and scope

The independent check enumerates full noncrossing permutations using four stacks, projects them onto both strips, and compares each eligible strip pair with the merge decision. It also checks every locally admissible assignment of these sizes, every witness returned by the recognizer, and which feasible assignments admit any monotone-interval witness.

| Columns | Eligible prescribed pairs, yes / no | Locally admissible labels with forced strip orders, yes / no | Foldable labels with no monotone-interval witness |
|---:|---:|---:|---:|
| 1 | 4 / 0 | 4 / 0 | 0 |
| 2 | 32 / 0 | 32 / 0 | 0 |
| 3 | 272 / 0 | 76 / 4 | 30 |
| 4 | 2,032 / 28 | 168 / 12 | 606 |

For example, the three-column assignment `110001110111`, in the [repository encoding](README.md#propagating-every-comparison-on-four-endpoints), has eight full orders. None has monotone intervals in every gap. The unrestricted recognition problem therefore requires additional ideas even if a future algorithm can choose the two strip witnesses freely.

Run `python3 check_merge.py` for the census. The recognizer `python3 forced_strips.py N BITS` distinguishes an input outside its class from a no-instance inside it. [Recognizer](forced_strips.py) · [Independent check](check_merge.py)
