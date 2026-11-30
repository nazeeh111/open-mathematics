# Copying independent order comparisons across a three-row map

For every even $t\ge2$ there is a fully MV-labeled $3\times(22+t)$ map that transmits **four independent bits** across $t$ spacer columns. Each bit is a comparison between two cell ranks in the chosen fold. Every valid fold gives the same four-bit vector on the left and right, and every one of the sixteen vectors occurs. A smaller $3\times(10+t)$ construction transmits two bits, using four distinct readout cells in each five-column terminal block. There are no external constraints or freely chosen input labels.

The terminal module also computes a Boolean operation. In its eleven-column local coordinates, let $x=[A_6<A_{10}]$ and $y=[B_7<B_{10}]$, the first two bits. In every valid local stack, $[A_5<B_{10}]=x\land y$. The other two bits can still take all four values independently in the full construction. This is an observable rank comparison at either terminal. To reduce a problem with an unbounded number of variables, one would still have to transport and combine enough independently chosen comparisons and prove that the resulting tests accept exactly the source solutions.

## The terminal module and a direct join

Use rows $A,B,C$, columns numbered from zero, and rank increasing from bottom to top. The five-column module has MV labels `1010111110111010101010` in repository order. Read the first bit as $A_0<A_4$ and the second as $B_1<B_4$. Enumerating every noncrossing stack of the module gives exactly four orders, one per bit pair. Name the four orders by their bit pairs.

Place a copy in the first five columns and a column-reflected copy in the last five. Reflection here transports **directed rank comparisons**: if one local cell must precede another, impose the same requirement on their images. Thus in width $n$ the right readouts are $A_{n-1}<A_{n-5}$ and $B_{n-2}<B_{n-5}$. Checkerboard parity translates all directed comparisons into actual MV labels.

For a separate width-ten example, join the two modules directly, with comparisons from column 4 towards column 5 decreasing in $A,C$ and increasing in $B$. The full labels are `10101111110000000110111010110111000100101011010`. In the order $11,01,00,10$, the matrix counting full stacks by their left and right states is $2I_4$. Restricting a stack to either module preserves all its hinge tests, so the sixteen state pairs exhaust the possibilities. For each pair, the [join checker](register_copy.py) tries every interleaving preserving both local orders and rejects exact same-page crossings with four stacks of open hinges. The corresponding [Lean computation](lean/RegisterCopy.lean) enumerates from the full labels and checks the eight recorded stacks directly against all crease directions and crossing constraints. Both procedures work with the [static layer-order criterion](README.md#the-layer-order-model).

## Extending the terminals to four bits

Two symmetric extensions increase the number of independent comparisons. Starting with the width-ten instance, add three columns on each end, then do this once more. Keep all old *directed* comparisons. Each time it suffices to specify the three new columns to the left and reflect their comparisons at the right. In the table, read the along-row signs from the new left boundary toward the old block, including the join to it; read the transverse signs at the three new columns. Plus means increasing rank in increasing row or column index.

| Extension | Along $A,B,C$ | Across $AB,BC$ |
| --- | --- | --- |
| Width 10 to 16 | `-+-`, `-+-`, `-++` | `-+-`, `+-+` |
| Width 16 to 22 | `---`, `+++`, `-+-` | `---`, `--+` |

At width 16 the left bits are $A_3<A_7$, $B_4<B_7$, and $A_0<A_3$. At width 22 they are $A_6<A_{10}$, $B_7<B_{10}$, $A_3<A_6$, and $A_1<C_2$. Read the right bits by reflecting each column index about the physical midpoint. The [exact enumeration](mirror_shell.py) counts eight full stacks at width 16, realizing all eight matching vectors. At width 22 it counts 92 stacks, realizing all sixteen matching vectors and no mismatches. Each extension restricts to a previously enumerated inner order, so it suffices to test all extensions of each such order. Dropping three columns translates the longitudinal page names by a common parity swap, preserving the internal crossing tests.

## Inserting the spacer into either construction

Place $t$ spacer columns between the modules. For each spacer column $j$ impose $C_j<B_j<A_j$. Prescribe the longitudinal directions between the modules as follows.

* From column 4 through column $4+t$, the $t$ successive steps to the right are decreasing in rows $A,C$ and increasing in $B$.
* The last step, from $4+t$ to $5+t$, is increasing in $A,C$ and decreasing in $B$.

For four bits, add the two three-column extensions in the table to the ends of this spaced two-bit map. The spacer and its two original five-column modules retain their directed comparisons, with all positions shifted six columns. The resulting readouts on the left are the width-22 readouts above; on the right reflect in width $22+t$. Together these instructions prescribe every hinge. The spacer cells have a forced total order. In each row they form a monotone chain. The rung at the *first* spacer column puts the greatest spacer $C$ below the least spacer $B$. The rung at the *last* spacer column puts the greatest spacer $B$ below the least spacer $A$. Thus the three rows form three separated intervals in the spacer projection. Terminal cells can lie anywhere among them.

### Expansion preserves each observed state pair

Inside the monotone part, replace one spacer column by three. In an old full order replace its cell $X$ in each row by three consecutive copies, named by their increasing physical column indices. Put the copies in decreasing physical order in $A,C$ and increasing order in $B$. This changes $t$ to $t+2$. The old incoming hinge uses the first physical copy, the old outgoing hinge the last. Page parity of all later hinges is preserved. The two new longitudinal hinges in each row have consecutive ranks, and all longitudinal hinges inherited from the old order keep their relative endpoints on their page. The three copies of each rung nest because the two row blocks have opposite internal orders. Rungs between other old cells retain disjointness or nesting with the expanded ones. Therefore the inflated order remains valid, and it retains both terminal states.

### Every sufficiently long counterexample would shorten

Let $K=100$ for the two-bit construction and $K=204$ for the four-bit construction. For $t>K$, select disjoint triples of successive longitudinal gaps among the $t-1$ gaps *strictly inside the spacer*. A triple consists of the steps from column $j$ to $j+3$, with all four columns in the spacer. It spans an open rank interval in each row. In a given row the intervals for the chosen triples have disjoint interiors, because that row is monotone. Intervals for different rows also have disjoint interiors, by the separation just proved. There are $\lfloor(t-1)/3\rfloor$ available triples. This exceeds the number of terminal cells, which is 30 for two bits and 66 for four. Some triple has no terminal cell in any of its three open intervals.

Delete spacer columns $j+1$ and $j+2$. In each row the two remaining cells $j$ and $j+3$ now occupy consecutive ranks: only the two deleted cells of their own row lay between them. The new longitudinal hinge therefore cannot cross anything, has the required monotone direction, and lies on the page required by the new column indices. All other surviving comparisons and page assignments are unchanged because two columns were removed. The last step into the right module is untouched. This shortens the spacer by two while preserving the observed state pair.

### Finite checks that suffice for every even length

For two bits, all four diagonal states occur at $t=2$, and no off-diagonal state occurs at $t=100$. Run `python3 register_distance.py` to reproduce these tests. The checker constructs the full crease data and, for each pair of terminal orders, considers every shuffle of three chains: the left module order, the right module order, and the forced spacer order. At each step it tries the next unconsumed cell of each chain if all of its directed predecessors are present. On each page a hinge to an already placed cell must close the last unmatched hinge. This excludes exactly the strict alternations on that page. It is an exhaustive search with only three choices at each step, and returns a witness or exhausts the pair. [Executable check](register_distance.py)

For four bits, the two outer extensions of the $t=2$ construction have all sixteen matching states. At $t=204$, each eleven-column terminal has 36 possible local layer orders. Of the $36^2$ pairs, 1,204 differ on some readout. The [four-bit verifier](register_four_distance.py) checks all 36 local orders for the conjunction identity (nine orders for each of the four pairs $(x,y)$), then rejects all 1,204 mismatched pairs at the cutoff. Its three chains are again the two terminal orders and the forced spacer order. In addition to the immediate stack check, if a hinge opens above earlier open hinges on its page, it must close before each of them. A known precedence in the opposite direction soundly rejects that branch. The memoization key retains the consumed prefix lengths and, for each page, the ordered list of non-spacer-only pending hinges with the number of spacer-only hinges beneath each. The spacer prefix determines the entire spacer-only stack in order because its endpoint order is fixed. These data therefore reconstruct all four pending stacks. An independent SAT check also rejected both mismatch polarities for each of the two added bits at $t=204$. The inner two bits are already matched by restriction.

Expansion carries the $t=2$ witnesses to every larger even length. A mismatch at an even length between 2 and $K$ would expand to one at $K$. A mismatch at an even length above $K$ would repeatedly shorten to one at $K$. The corresponding cutoff check therefore excludes every mismatch. The finite cutoff does not require counting all folds or identifying a canonical interleaving of the terminal layers.

The Lean certificate covers the direct width-ten construction. The two cutoff checks, expansion and shortening give a separate computational and mathematical proof for the arbitrarily long spacer.


## Reproducing the four-bit check

In the problem directory, the following commands generate the base witnesses and replay the cutoff with an independent C++ search. Its input is the complete directed grid, the spacer order and the enumerated terminal states. The native search checks the hinge pages and verifies the spacer order by reachability. [Native cutoff checker](register_four_cutoff.cpp)

~~~sh
mkdir -p lean/.build
python3 register_four_distance.py --base-only
c++ -O3 -std=c++17 register_four_cutoff.cpp -o lean/.build/register_four_cutoff
python3 register_four_distance.py --cutoff-data | lean/.build/register_four_cutoff
~~~

Run `python3 register_four_distance.py --labels 204` to emit just the MV assignment in repository order. The default Python command performs both searches without a C++ compiler.
