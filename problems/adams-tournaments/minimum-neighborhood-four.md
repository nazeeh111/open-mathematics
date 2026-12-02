# Failure of outgoing averaging at degree four

Let x beat a four-vertex tournament O with outgoing masks (2,4,9,3) on labels 0,1,2,3. Let B,U,V be three disjoint transitive chains of sizes 3,12,12. All three chains beat x. Set the remaining cross-edges by

- O → B, U → O, V → O;
- B → U, U → V, V → B.

This is a 32-vertex tournament. The outdegree of x is four. Each member of O has at least one neighbor in O and three in B. Each B-vertex beats all of U, and each member of U or V beats O and x. Thus x has minimum degree in the outdegree ordering.

The signed changes for the four edges from x, in order of their other endpoint, are

| Endpoint | Change |
| --- | ---: |
| 0 | +15,260,034,462,450,938 |
| 1 | +15,354,574,429,450,591 |
| 2 | −14,136,512,852,656,785 |
| 3 | −15,669,073,319,930,986 |

Their sum is **+809,022,719,313,758**. Hence strict negativity of the sum from the [cyclic degree-three proof](minimum-neighborhood.md) fails at outdegree four. The last two outgoing edges in this example strictly decrease the total. Whether some outgoing edge must do so at degree four remains open in this investigation.

## Exact computation

Delete x. For each endpoint a in O, count +1 for each path starting elsewhere in O and ending at a, and −1 for each path starting at a and ending outside O. This gives the reversal change by the pivot identity.

One implementation lists abstract path words on seven individually labeled vertices O ∪ B and two symbols standing for nonempty runs in U and V. The seven labels cannot repeat. Each U-run follows a distinct B-vertex, and each V-run follows a U-run, so this enumeration terminates. For k runs in a chain of size t, assigning its vertices to k named nonempty runs or leaving them unused uniquely determines the increasing path within each run. This gives

$$F(t,k)=\sum_{j=0}^k(-1)^j{k\choose j}(k+1-j)^t.$$

Words with u U-runs and v V-runs carry weight F(12,u)F(12,v). Their signed sum is exact, since every path compresses uniquely to its word and assignments.

A second implementation treats each visited B-vertex as a single label carrying either no chain run, one U-run, or U- then V-runs. All carried runs follow their B-vertex directly. For each of the 27 assignments of these states to the three B-vertices, a label with a nonempty run is mandatory. Its outgoing transitions follow the last chain it visits. A singleton B-label instead retains the original B transitions. This leaves only seven labels on which to enumerate simple paths. The checker compares the two implementations on every coefficient before substituting the chain lengths. The positive aggregate coefficient 18 of F(t,3)² explains the eventual positive drift when both chains have the same growing size.

Run `python3 minimum-neighborhood-four.py` from this directory. [Checker](minimum-neighborhood-four.py) · [Transcript](minimum-neighborhood-four.txt)
