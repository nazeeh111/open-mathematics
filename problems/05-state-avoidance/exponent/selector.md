# From a sparse alphabet to binary rows

An intermediate construction can use one symbol per local operation without paying a factor equal to the number of operations in the number of states. This is useful when testing switches that move a hole to a neighbouring slot.

Let a complete, strongly connected, synchronizing table have $m\ge2$ states, $k\ge2$ symbols, target $q$, and shortest avoidance length $D$. Let $s$ count the pairs $(x,i)$ for which symbol $i$ moves state $x$, and let $l=\lceil\log_2 k\rceil$. There is a complete, strongly connected, synchronizing **binary** table with at most $4(1+2m+ls)+1$ states, with a target requiring at least $2(l+1)D$ letters. The proof includes malformed and incomplete selector words and all initial states.

## A separate target

Use a start position for each old state and a new state called the guard. Selector letters leave the guard at the guard. A commit letter sends the guard to the start of $q$. From any collection of starts, a selector string followed by commit applies a single old symbol or the identity, with results at their new starts except that results equal to $q$ go to the guard.

While a simulated word and all its prefixes still hit $q$, the image just after commit contains the guard and the starts of the whole simulated image. Initially they are all present. When the next old image contains $q$, the corresponding simulation supplies the guard and the previous guard supplies the start of $q$. All other required starts arrive directly. Selector letters at the end cannot remove the guard. Consequently, any raw word missing the guard has a decoded prefix missing $q$. Further starts in the raw machine cannot invalidate this implication.

Require that empty selection means identity. A command followed by an extra commit acts exactly on the starts, even for results equal to $q$, and restores a guard initially present. Hence all starts can reach each other, they can reach the guard by committing at $q$, and the guard can reach every start. Keep only selector positions reachable from starts. Each commits into the guard or a start, proving strong connectivity.

For synchronization, take a reset of the old table to a point $y\ne q$, available by strong connectivity. Implement it by the commands with extra commits. First commit once to enter the guard and starts. After the simulated reset at most the guard and the start of $y$ remain. An empty commit puts them both in the starts, since $y\ne q$. A second simulated reset finishes.

## Selectors

First use two selectors 0 and 1 and a separate commit, giving three letters. At state $x$ use a trie for the $l$-bit codes of the symbols moving $x$. Its root is the start of $x$. An absent extension leads to a private failure state fixed by selectors. Commit at any position other than a leaf returns the identity result. All too-short strings, overlong strings and unused codes therefore act as identity. A code absent just because it fixes $x$ also gives the right result. There are at most $m$ roots, $m$ failure states, $ls$ nonempty prefixes and one guard. Each decoded nonidentity command needs at least $l+1$ letters.

Now apply the same guard construction to this ternary table. A single selector cycles through four positions at each state, starting at identity, with the other three for the three letters. Commit at the chosen position implements that symbol, with the same guard convention. This takes four states per old state and one new guard. Every decoded nonidentity command needs at least two letters. The two lower bounds compose. A full input of length strictly below the stated product cannot avoid the final guard.

In particular an infinite family with $k$ polynomial, $s=m^{1+o(1)}$ and $D=\Omega(m^{3/2+\delta})$ would yield a binary counterexample, for example with exponent $3/2+\delta/2$ for sufficiently large sizes. This implication supplies no such family on its own.

## Finite check

Run `python3 -IB selector.py | diff -u selector.json -`. The program constructs all rows, searches inverse subsets from the actual targets, checks the decoded shortest raw words, tests the simulated action on every state and applies explicit reset words to the whole state set. It checks all eligible two-state tables with two, three or four labelled symbols, then seeded examples and the seven-state example from the block search. The last example has lengths 12, 25 and 84 on 7, 27 and 109 states respectively. These are checks of the translation, without a growth claim.

[Selector.lean](lean/Selector.lean) proves that strong connectivity transfers and proves the lower bound for every raw word under the decoder properties. The synchronization proof assumes a reset to an old state different from the target and constructs a reset of the enlarged table. Strong connectivity supplies the premise in the written argument above. The two finite decoder constructions and their state counts are written arguments and are implemented in [selector.py](selector.py). Run `sh lean/replay.sh` here with Lean 4.19.0 to check all three implications. The [reports](lean/axioms.txt) list only `propext` and `Quot.sound` for these results.
