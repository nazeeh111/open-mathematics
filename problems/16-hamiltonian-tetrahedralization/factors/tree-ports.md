# Hamiltonian boundary cycles with prescribed contacts on a tree of cycle blocks

Consider a vertex tetrahedralization of a simplicial convex 3-polytope whose dual is a bridgeless cactus. Thus each nontrivial block is a cycle. Its boundary facet graph has a Hamiltonian cycle. Moreover at **any specified boundary facet** we may prescribe which two of its three incident facet adjacencies the cycle uses. This is an incidence statement and the resulting tetrahedralization existence implication applies in every realization of the same simplicial boundary type. A single tetrahedron also has the claimed boundary property, since its facet graph is a complete graph on four vertices.

We use the cycle-block decomposition: the root is the ring around an interior edge, and an attached ring intersects the preceding one in a tetrahedron on the two opposite interior edges. A root ring has at least three sectors. A nonroot ring consists of its parent sector and a chain of at least two further sectors. A terminal sector contributes two boundary triangles, one on either pole. For clarity the finite argument below allows arbitrary arities, depths and independent choices of children. It does not require the equal-depth binary branching of the [forward-sink example](trail-sink.md).

## Path systems on four external edges

In a sector with tetrahedron $pqxy$, index its exterior sides $px,py,qx,qy$ by $0,1,2,3$. An external side denotes one edge from this patch to the neighboring boundary facet outside it. Add an abstract terminal at that side. Select a set of edges through the patch so that every true facet vertex has degree two, counting the selected terminal edges, and each component is a path whose ends are distinct terminals. A single true facet with two terminal edges is allowed. Thus a traversal is encoded by one pair or two disjoint pairs of terminals. For example $01|23$ means two disjoint paths covering all facets, with the indicated ends. We call the set of all possible codes the signature.

For a terminal sector the interior graph is two vertices joined by one edge. Its four external edges split into two at each vertex. The exact possible codes are $02,03,12,13,01|23$. These include a path through both facets and the cover using each separately. Two neighboring sectors in a chain join the right column of the first to the left column of the second, preserving row: join port 1 to the next port 0 and port 3 to the next port 2. The exposed ports of the resulting chain, in row-major order, are the outermost ports of the two pieces. Given a code from each piece, require agreement about use of each joining edge, glue the paired ends, and discard a choice that creates a cycle inside the chain. Read off the pairing of its remaining path ends. This computes the exact signature of the union: restriction of any valid solution gives these two path systems, since a closed internal component would be disconnected from the exposed terminals.

To make a proper nonroot patch from its chain of $k\ge2$ child sectors, transpose its exposed row and column labels. Indeed the new ring is around $xy$ with ordered neighboring vertices $p=t_0,t_1,\ldots,t_k=q$. The child sectors have rows $x,y$ and successive columns $t_{i-1},t_i$, so the finished patch has the parent's rows $p,q$ and columns $x,y$. At the root connect the successive right-to-left columns around the ring including the final join. The criterion there is precisely one closed component and no free ends.

## A three-entry induction

The following sufficient subsets of possible codes provide a small hand-checkable certificate.

$$
\begin{array}{c|l}
A&02,03,12,13,01|23\\
B&01,23,02,13,01|23,02|13\\
C&01,23,03,12,01|23,02|13
\end{array}
$$

Write $A^+=A\cup\{02|13\}$. The table gives a subset available after a single chain join, before transposing. Entries follow by trying the two input codes and matching the two joining edges as above. For example joining two copies of $01|23$ retains $01|23$ by continuing both rows. Joining two $02|13$ codes this way would create a closed proper component and is discarded.

$$
\begin{array}{c|ccc}
& A&B&C\\
A&B&A^+&C\\
B&A^+&B&C\\
C&C&C&C
\end{array}
$$

Consequently any chain has at least one of $A,B,C$ available. For a chain of length at least two the stronger alternatives are $A^+,B,C$. Transposition takes these three to $C,B,A^+$, respectively. The terminal case has exactly $A$, so induction works at every depth. The [exact checker](tree-ports.py) also computes the full signatures. For both patches and chains there are eleven reachable signatures; the program validates all 1,331 possible three-signature root joins. Rings longer than three are covered by combining consecutive sectors into a single proper chain.

For prescribed contacts choose the root at the cycle containing the tetrahedron owning the marked facet. That tetrahedron lies in just one cycle, since two cycles through it use all four of its faces. It therefore occurs at an empty sector and the two true boundary triangles there are the two vertices described above. Treat this as the first of three root pieces, grouping the middle sectors into a chain when necessary. Requiring a chosen edge unused at one of the two primitive vertices restricts the available codes as follows.

| Unused edge | Allowed codes |
| --- | --- |
| Top left external edge | $12,13$ |
| Top right external edge | $02,03$ |
| Bottom left external edge | $03,13$ |
| Bottom right external edge | $02,12$ |
| Shared edge of the two primitive facets | $01\mid23$ |

For each row and each choice of $A,B,C$ for each of the other two pieces, at least one compatible triple joins to a single closed component. This is a 45-case certificate by the same pairing rule. The exact checker tests all five rows against all $11^2$ reachable signatures, for 605 checks. Every cubic boundary facet has exactly three incident edges, so forbidding one prescribes the other two.

## Reproduction

Run `python3 tree-ports.py`. It uses only the Python standard library. It verifies signature closure, all marked and unmarked joins, and actual facet cycles for a triangular bipyramid and a 26-facet example with unequal arities and depths. For a particular rooted tree, supply `--tree input.json`, where the root is a list of at least three sectors, each either `[]` or a list of at least two child sectors. An optional `--forbid 0` through `--forbid 4` selects a row of the table at the first, empty sector. The output lists the triangular facets in cycle order and independently checks them against face incidence in the tetrahedron list.

Nazeeh Abdul-Hadi selected the universal existence question. OpenAI Codex derived and verified the finite traversal argument.


[The Lean verification](../lean/CactusPorts.lean) proves that compatible choices exist on every recursive patch expression and at an arbitrary marked terminal sector. It checks how terminal pairs join, whether a closed component detaches, and how the sufficient sets of choices propagate through the construction. Its interpretation as a traversal of an actual polytope uses the [geometric decomposition](cactus.md).
