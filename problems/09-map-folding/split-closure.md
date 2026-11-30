# Testing both directions of every unresolved comparison

The [six-column obstruction](README.md#propagating-every-comparison-on-four-endpoints) suggests a polynomial extension of four-endpoint propagation. First enforce Maekawa and compute the transitive and four-endpoint closure. For every incomparable pair $a,b$, separately close the relation with $a<b$ and with $b<a$. Reject if both branches contradict. Otherwise add every comparison common to all surviving branches, including all comparisons of a sole survivor. Continue sweeping the pairs and taking ordinary closure until the relation stops changing.

This rule is sound because every full order must survive in its corresponding branch. It runs in polynomial time: a sweep uses at most two polynomial closures per pair, and every nonterminal sweep adds a strict comparison. There are only quadratically many comparisons. Closing each branch here means applying the original four-endpoint rule; an unbounded recursive case split is a different algorithm.

**The stronger rule is incomplete.** In repository label order a $3\times13$ counterexample is

~~~text
10001001011010011000010110110101001001001000010101000101101101
~~~

Ordinary closure stops with 344 comparisons. Testing both directions to the stronger fixed point leaves 416, with no contradiction. Starting from this relation and committing to $0<9$ makes the stronger test reject. Committing to $9<0$ also makes it reject. The two refutations prove that there is no full order. Direct stack enumeration and an independent transitive-tournament SAT encoding both reject the same assignment. This example rules out the stated single level of exhaustive case analysis. Whether any fixed number of nested levels suffices for the whole input class remains undetermined.

The [checker](search_closure.cpp) accepts the following commands from the problem directory:

~~~sh
c++ -std=c++20 -O2 search_closure.cpp -o search_closure
./search_closure 13 --probe 10001001011010011000010110110101001001001000010101000101101101 0 9
~~~

The implementation represents a reachable set in one 64-bit word and supports up to 21 columns. This implementation limit plays no role in the soundness or polynomial-time analysis of the rule. For an independent check of infeasibility with CaDiCaL installed, pass its path to `sat_check` in [equality_stream.py](equality_stream.py).
