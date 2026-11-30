# Avoidance counted by gate uses

For this experiment the target is fixed by the rotation letter, which cycles every other state. The cost is the number of occurrences of the singular letter, called the gate. Rotations are free.

There exist strongly connected synchronizing automata with this structure that require five gate uses to omit the target. For example, on states 0 through 12 with target 12, take
```text
b = 1 2 3 4 5 6 7 8 9 10 11 0 12
a = 10 12 6 12 2 12 0 12 9 12 1 12 5
```
The successive exact gate layers have 1, 1, 8, 29, 41 and 50 images for zero through five gates. The first five layers all contain the target in every image. The fifth-gate layer includes an avoiding image. Ordinary shortest-word breadth-first search gives length seven, and a shortest reset has length eleven.

The [replay](verify.py) checks four sampled witnesses of sizes 13, 16, 17, and 22. It enumerates every block $b^t a$ at every gate layer through the first omission. It also checks the unweighted graph and the original subset automaton, independently of the C++ search. Run `python3 verify.py | diff - verified.txt`.

The [generator](search.cpp) samples irregular outer maps and contiguous, arithmetic, or irregular target fibers. For the 13-state witness, run `clang++ -O3 -std=c++20 search.cpp -o /tmp/gate-cost` and `/tmp/gate-cost 13 500000 174`. Random-search outputs depend on the library's shuffle implementation. The fixed witnesses replay independently.
