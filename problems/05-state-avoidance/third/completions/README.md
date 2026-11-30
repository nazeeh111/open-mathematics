# Exact auxiliary-map completion

This search fixes a strongly connected, synchronizing base DFA $B$ on $m$ states. For each nonempty proper target $P$ whose avoidance distance in $B$ is at least $2m$, it searches for a map $h$ that is constant on $P$ and leaves the avoidance distance in $B+h$ at least $2m$. The common value on $P$ may be any state. Each state outside $P$ has an independent destination from the entire base. Thus there are $m^{1+|X\setminus P|}$ possible maps for a given $P$. A completion surviving this test would yield a counterexample on $m+1$ states by the [exact splitting transfer](../amalgamation/).

The sharp five-state base, the sharp seven-state base, and the sharp seven-state base with two singular letters have respectively 12, 37, and 37 hard targets. For every map in all three cases, some short avoiding word uses the added letter exactly once. Zero completed maps even reach the stage that checks words with multiple occurrences. The full catalog exhausts 5,545 hard base–target pairs across 33 runs at cutoff $2m$ and finds zero completions. Their domains represent 40,979,420,662 candidate rows before pruning. Mixed-prefix search tests 79,231 complete rows. The complement caps leave 28,835 hard targets outside the searched slices. [Complete results](results.txt)

| Base catalog | Hard targets searched |
| --- | --- |
| Sharp five- and seven-state bases, including both-singular seven-state base | All |
| Reference family on 6–12 states | All |
| Reference family on 13–16 states | Complement size at most three |
| Selected exception-family tables on 8–10 states | All |
| Selected previous hard-fiber tables on 7–11 states | All |
| Selected previous hard-fiber table on 12 states | Complement size at most three |
| Černý bases on 5–9 states | All |
| Černý bases on 10–12 states | Complement size at most two |

The lower-cutoff controls recover the six-state map `aaeeef` for $P=\{c,d,e\}$. Its exact avoidance distance is 11, and its split attains 12 on seven states. On the seven-state control `facfgde cafgedb`, an added row `facfedg` preserves distance 12 for $P=\{a,d\}$. It differs from both base rows. Its split has exact distance 13 on eight states. The [independent check](verified.txt) confirms both automaton hypotheses and computes these distances by reverse images on the base and forward images on the extension.

## Search argument

Let $T$ be the distance sought and let $d_{\rm pre}(S)$ be the shortest old-letter word taking the full set to $S$. First compute these distances by breadth-first search on forward images. A target $P$ is discarded if any such $S$ at depth less than $T$ is disjoint from $P$.

For each remaining $P$, a reverse-image search records $d_{\rm rev}(U)$, the least length of an old-letter word with inverse image $U$ from $P$. A second subset pass computes $d_{\rm tail}(I)$, the least $d_{\rm rev}(U)$ over sets $U$ disjoint from $I$. Thus $d_{\rm tail}(I)$ is the shortest old-letter escape from image $I$. To survive, a map must satisfy

$$
d_{\rm pre}(S)+1+d_{\rm tail}(h(S))\ge T
$$

for every reachable $S$. Equivalently, for every pair $(S,U)$ with $d_{\rm pre}(S)+1+d_{\rm rev}(U)<T$, at least one destination of $h$ on $S$ lies in $U$. Each such requirement is a disjunction over map entries. All entries indexed by $P$ share one variable. If the variable set or permitted destination set only grows, the clause becomes weaker. This removes redundant clauses without restricting any admissible assignment.

Propagate each clause against the current destination domains. A clause with no possible literal rejects the branch. A clause with exactly one possible literal restricts that variable to the literal's accepted values. If propagation is inconclusive, branch over all values in one remaining domain.

For each complete assignment that passes this stage, breadth-first search in $B+h$ visits mixed prefixes. At each possible last occurrence of $h$, the old-letter tail table detects any short avoiding suffix. Every short avoiding word containing $h$ has such a last occurrence. A failure produces a reusable clause. Every admissible map must change at least one map entry used earlier in the witness, or must make the input to the last $h$ hit the inverse image of the witnessing old suffix. If no earlier accessed entry changes, the mixed prefix reaches the very same input to the last $h$. The learned clause is therefore necessary for every true completion, including ones in other branches.

The node budget is per target. An exhausted target has every constant-on-$P$ map certified by the clauses or explicitly checked against the distance. The reported `outside_slice` field counts hard targets beyond the configured complement cap. A slice that excludes targets makes no claim about those targets. `leaves` counts completed assignments tested by mixed-prefix search. `learned` counts failed completed assignments that contributed a new clause.

## Replay

Run `./replay.sh` with a C++20 compiler and Python 3. The [catalog](cases.py) records the fixed bases, criteria for selecting previous witnesses, and complement caps. The independent verifier checks hard-target counts and complement-cap exclusions, constructs each surviving extension explicitly, and checks its hypotheses and distance. It also enumerates every literal auxiliary row without constraint pruning for the five-state sharp base, the five-state Černý base, and the six-state positive control.
