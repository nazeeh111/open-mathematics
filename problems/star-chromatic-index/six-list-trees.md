# Sharp list obstructions with six colors on trees

Fix any repair radius r ≥ 2. There are three disjoint subcubic trees with a prescribed star six-edge-coloring and a degree-two terminal in each. A color is *clearable* at a terminal if some star coloring obtained by edits within r old edge levels leaves its first palette fixed and that color absent from the first two levels. The first level consists of the edges at the terminal. A clearable color allows a new pendant edge of that color. An admissible pendant need not in general be clearable.

The examples below offer clearable lists of sizes (2,3,3) and (2,2,4), respectively. In either case there is **no** proper star coloring after connecting a new center to all three terminals if all old edges beyond radius r retain their prescribed colors. This holds even if all first palettes may change and all edits may be simultaneous. The graph obtained by inserting the center is itself a tree and admits a strong five-edge-coloring. Thus the obstruction concerns attachment to a prescribed exterior. Taking r arbitrarily large rules out a uniform repair radius. The three terminal distances in the deleted graph are infinite.

## Rooted branches

Use the state and recurrence of the [recursive pendant construction](recursive-bridge-ports.md). The branch cap (incident with the terminal) has color a. For b ≠ a, k(b) counts the edges after the cap in the maximal alternating a,b path into the branch. A state such as 2[3:1,5:2] has two positive entries and k(b)=0 elsewhere. Two branches with caps a,b fit at a root precisely when a ≠ b and k(b)+l(a) ≤ 1. With a new parent cap c, also require c outside {a,b} and k(c),l(c) ≤ 1. Its two entries then have lengths 1+k(c) and 1+l(c).

The two recursively realized families needed here, up to permutation of the six names, are

* A = {0[1:1,2:2]},
* B = {0[1:2,2:2], 3[1:1,2:1]}.

For A use its singleton state in the baseline. For B take its first state. At any depth each surviving cap state belongs to its designated family when all edges below the editable layers are frozen. Both alternatives of B can be realized by changing only its cap while keeping its two lower A branches in their baselines. This follows from the second row of the [merge table](recursive-bridge-ports.md). Thus replacing each displayed A or B by r expansion layers and its finite frozen frontier enforces all upper bounds below. Taking r expansion layers even for a cap at level two only enlarges the region covered by the upper-bound argument. The choices exhibited below involve at most two changes, both at level two.

## Two types of terminal

For the **two-list terminal**, join the A branches

    0[4:2,5:1]      1[4:1,5:2].

The first palette remains {0,1}. Colors 4 and 5 each complete a length-four alternating path with a new pendant. The only possible pendant colors are 2 and 3, both absent on the first two levels of the baseline.

For the **three-list terminal**, keep the A branch 2[3:1,5:2] on one side. The other side has a root-incident cap of initially unspecified color and two B child branches

    4[0:2,1:2] or 5[0:1,1:1],
    0[1:2,4:2] or 5[1:1,4:1].

The child cap pair (4,0) violates compatibility since both alternating continuations have length two. The pair (5,5) violates properness. Each of the pairs (4,5) and (5,0) permits just the parent colors 2 and 3, with both new entries of length one. The fixed sibling cap 2 rules out parent color 2. The other root branch therefore has exactly two possible states

    3[4:1,5:1] or 3[0:1,5:1].

Both fit the fixed A sibling. They are realized by picking the indicated pair of B alternatives. Their underlying edge sets coincide and switching between them changes only the two B caps. The terminal palette remains {2,3} in every admissible exterior repair. The A branch blocks pendant color 5. Each of 0,1,4 can be cleared from both levels using one of the two displayed states, and hence these are exactly the possible pendant colors.

## Obstructions at the center

For lists of sizes **(2,3,3)** use one two-list terminal X and two three-list terminals Y,Z. Whichever of 2,3 the spoke at X receives, it occurs on a flank at both Y and Z. If the spoke at either of those two sites receives 0 or 1, that color occurs on a flank at X. These two flanks and the two spokes form a bichromatic four-edge path. Consequently both Y and Z must use 4, violating properness. This argument covers every repair within the prescribed radius since restricting an augmented coloring to each branch and its spoke gives an admissible pendant coloring.

For **(2,2,4)** take two copies of the two-list terminal, swapping 0 with 2 and 1 with 3 in the second copy. The two first palettes and the two offered lists are interchanged. Every choice of spokes now produces a bichromatic four-edge path between these sites. The third terminal may be the center of a cherry with leaf edges colored 4 and 5, which offers all four other colors with its first palette fixed. Allowing arbitrary changes even on that entire third tree still leaves the obstruction between the first two sites.

For comparison, any subcubic tree has a strong five-edge-coloring. Root it at the inserted center. Color its root edges distinctly and, at each subsequent vertex, choose distinct colors for its children outside the already assigned palette of its parent. There are at least two such names for at most two children. This prevents repeated colors at line distance at most two. No graph here is a counterexample to the universal conjecture.

Run `python3 six_list_trees.py`. It checks the recurrences and the exact terminal states, builds both forests at radii 2 through 5, verifies their prescribed colorings and clearability witnesses, and constructs strong colorings of the augmented trees. At radius two a separate constraint traversal exhausts all six old editable edges and the new pendant, accepting precisely two assignments for the two-list terminal and six for the three-list terminal. The induction above supplies the arbitrary-radius conclusion. The [Lean check of recursive families](RecursivePorts.lean) covers the underlying A/B recursion; the concrete terminal combinations here have Python checks and written proofs.
