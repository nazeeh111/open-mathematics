# The nondecreasing edges can contain a directed triangle

Let W contain the edges whose single reversal weakly increases the total number of simple directed cycles. A prime tournament on 18 vertices has three edges 0 → 1 → 2 → 0 in W. Reversing any one of them increases the count from 188,912,652 to 188,917,865. Thus an ordering compatible with every arc of W need not exist. The tournament itself has 39 decreasing reversals and satisfies the tournament conjecture. [Direct census](score-basin-W.txt)

## Construction

Begin with the directed triangle on residues 0,1,2 modulo three. Adjoin an ordered list of exterior triples, each a directed triangle r → r+1 modulo three. All edges between distinct exterior triples point from the earlier triple to the later one. In the first exterior triple a main vertex i beats residues i and i+1. In each of the next k triples it beats residue i only. All other incidence with the main triangle is toward the main vertex. Shifting residues simultaneously by one in all triples is an automorphism.

The fixture takes k=4. It has no nontrivial proper module. The only nontrivial strongly connected component of W is the main triangle. The three vertices of the first exterior triple are sources of W and the three vertices of the last are sinks. The [audit](score-basin-W-audit.py) tests every subset for being a module and computes the transitive closure of W. Each of the 51 rows of the reversal census represents an orbit of three directed edges. Exactly 13 rows have negative changes and 38 have positive changes. For example, reversing 0 → 4 removes 57,948,521 cycles.

**Primality for all k ≥ 1.** Any module containing two vertices of a triple must contain its third, which distinguishes them. Each exterior vertex distinguishes two main vertices and each main vertex distinguishes two vertices of any exterior triple. Thus a module containing a complete triple must be the whole tournament. If it contains vertices v,w from two different exterior triples, with v earlier, the cyclic successor of v loses to v and beats w, so the module contains two vertices of the earlier triple. Finally suppose it contains a main vertex u and an exterior vertex v. If v is outside the last triple, the two last-triple vertices beating u both lose to v and must join the module. If v is in the last triple, the two first-triple vertices beaten by u both beat v and must join it. This exhausts the possible pairs in a nontrivial module.

## Change throughout the family

For every k ≥ 0, each main-triangle edge has change

$$\frac{905+90k+(684k-2525)10^k}{405}.$$

This is strictly positive for every k ≥ 4. These examples have decreasing edges elsewhere. For instance 0 → 3 has no two-edge shortcut and lies on a triangle when k≥1. The vertex of residue 1 in a later triple sends an arc to 0, and 3 beats it. The [shortcut injection](structure.md) therefore gives a strict decrease for k≥1.

**Proof of the formula.** Cut a cycle at the distinguished edge 0 → 1. Its signed reversal change is the number of simple paths 0 to 1 minus one for the direct edge, minus the number from 1 to 0. For each ordered endpoint pair s,t, paths either avoid the third main vertex w or use it exactly once. In the first case choose an exterior path from s to t, where the empty choice is allowed exactly when s → t. In the second choose two disjoint exterior paths, one from s to w and one from w to t, with the same empty-choice convention for each. Endpoints in this description indicate the required boundary arcs from and to main vertices. All exterior runs visit triples in increasing order and stay in each visited triple for a single nonempty directed path.

For each exterior path slot record status 0 (unused so far), 1 (open) or 2 (finished). On visiting one exterior triple, choose zero or one internal directed path for each slot, disjoint between the slots. An empty choice leaves its status unchanged. A nonempty choice is permitted in status 0 if its first vertex is beaten by the specified main source; in status 1 it is always permitted, since an earlier exterior triple beats the new triple. The next status is 1 or, if its last vertex beats the specified main target, 2. Status 2 allows only an empty choice. Accept status 2 at the end, and also status 0 when the direct arc exists. Each nonempty path has a unique transition to status 2 at its last visited triple. These rules count the required paths without any choice of cyclic root.

The [integer transfer](score-basin-transfer.py) uses one state vector for each of the four path counts in the signed difference. The dimensions are 3,3,9,9. A constant coordinate gives the subtraction of one, for total dimension 25. After processing the first exterior triple, every subsequent step applies the same matrix M. Order the states by increasing status in each slot. Transitions only increase statuses, making M triangular. Its diagonal entries count ways to stay in a state. With zero open slots there is one way. With one open slot there are ten ways, the empty choice and the nine nonempty directed paths of a directed triangle. With two open slots there are 31 ways: 1+2·9+12, where the final 12 counts ordered pairs of disjoint nonempty paths. Including the constant coordinate, the resulting multiplicities are 13, 10 and 2 for entries 1, 10 and 31.

The characteristic polynomial is consequently (z−1)¹³(z−10)¹⁰(z−31)². By Cayley–Hamilton the changes satisfy its order-25 recurrence. The displayed formula also satisfies the recurrence since it is a linear combination of 1, k, 10ᵏ and k10ᵏ. The transfer computes the first 25 terms by the path rules and checks each term against the formula using integer arithmetic. The [check output](score-basin-transfer.txt) gives the initial changes and the verified diagonal counts.

## Limits of this construction

For k=1 through 5, direct recounts show that each first-triple vertex is a source of W and each last-triple vertex is a sink. Rotation reduces this test to all incoming arcs at one first-triple vertex and all outgoing arcs at one last-triple vertex. The [maximum changes for these two sets](score-basin-sources.txt) are strictly negative for each k. This bounded check leaves strong connectivity of W unproved or unrefuted for general strong tournaments.

At k=4, vary only the arcs between the first and last exterior triples, retaining their simultaneous rotation. There are eight choices: bit d of a mask orients from first-triple residue i to last-triple residue i+d, and a zero reverses that orbit. The original mask is 7. Masks 0,2,4 and 6 eliminate all shortcut-free arcs on triangles, but the main-triangle reversal becomes decreasing. In fact all seven altered masks make it decreasing. The [recount](score-basin-boundary.txt) reports the mask, shortcut-free arc count, total cycles and main-edge change.

## Reproduction

The [direct checker](score-basin-W.cpp) counts cycles from their least vertex, independently of the transfer. Its subset states record the vertices visited above that root and the current endpoint. From a state it counts closures to the root and extends to each unused out-neighbor. It recalculates the total after each representative reversal. All counts fit in signed 64-bit integers since even the number of arbitrary distinct-vertex words through length 18 is less than e·18!.

```sh
c++ -std=c++17 -O3 score-basin-W.cpp -o score-basin-W.local
./score-basin-W.local | diff - score-basin-W.txt
./score-basin-W.local sources | diff - score-basin-sources.txt
./score-basin-W.local boundary | diff - score-basin-boundary.txt
python3 score-basin-W-audit.py
python3 score-basin-transfer.py | diff - score-basin-transfer.txt
```
