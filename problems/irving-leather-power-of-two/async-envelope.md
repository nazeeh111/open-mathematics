# Testing asynchronous halves of two connected middle graphs

Consider a cut consisting of a transition between two disjoint perfect matchings p and q. Before p allow any no-return history in a four-regular bipartite graph G and after q allow any such history in its complement. A history may omit edges and may use unsynchronized exchanges of different lengths. For the central move allow independent selection of the cycles between p and q. The subset sum at the join is bounded by the same omission/inclusion argument as in the [Latin computation](latin-half.md).

From a boundary matching, index available women by their current men. Let D have arc i→j when man i may still receive j's woman. Each possible first nontrivial exchange is a directed cycle C. After moving, consume its new edges and relabel the remaining permissible edges by the new current owners, obtaining D'. An upper bound U for the maximum number of ideals of a legal history satisfies the recursive construction

    U(D) = max over C of U(D') + U(D restricted to men outside C)

when D has a cycle, and U=1 on an acyclic graph. For the first summand fix the first cycle as included. For the second, that cycle is omitted and no selected event can have a predecessor touching its men. Those remaining eligible events form a single restricted history on the other men and their original women. The recursion relaxes the requirement that both branches arise from the same future history. It only evaluates U on smaller edge sets. Distinct strongly connected components cannot exchange partners: moves permute columns within a component and can never create a cycle across components in the condensation DAG. Their independent counts therefore multiply.

The maximum number of prefix choices supported on S is bounded by U(D restricted to S). After fixing the first move C of the same history for all S, the refined bound at S is the smaller of this original number and

    U(D' restricted to S minus C) + 1[C contained in S] U(D' restricted to S).

This follows by conditioning on selection of C. Stopping without a move gives all ones, which is dominated by any allowed first move. Project onto central cycle unions and maximize the product sum over the two choices of first moves. For efficiency the program skips this refinement if the original bound is already at most 268.

For graphs 8 and 190 in the [Latin graph list](latin-half-graphs.txt), the separate-coordinate bounds peak at 328 and 368. Refinement gives reported ceilings of 282 and 292 respectively. The number of endpoint pairs still above 268 falls to 104 of 92,416 for graph 8, and 256 of 73,984 for graph 190. These are possible search locations, not witnessed counts. Correlation beyond the first move is needed to close either case with this procedure.

```sh
c++ -std=c++17 -O3 async-envelope.cpp -o async-envelope.local
sed -n '8p;190p' latin-half-graphs.txt | ./async-envelope.local
```

The output columns give input index, number of boundary matchings on each side, full-set bound on each side, separate-coordinate bound, refined bound, and unresolved endpoint count. [Recorded output](async-envelope.txt)
