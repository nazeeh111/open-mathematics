# Sharp seven-state witness in Lean

The binary transition rows are `fdbcdbg` and `aagggfe`, with states `a` through `g` numbered 0 through 6. Both letters are singular. The automaton is strongly connected and synchronizing. Its exact avoidance distance for state `g` is 12, attained by `aabaaaabaaab`. Its exact reset distance is 17, attained by `aabaaaabaaabaaaab`.

[SharpSingular7.lean](SharpSingular7.lean) represents an image by its increasing list of states. Each cumulative frontier contains the previous frontier and both one-letter successors of each of its images. A Lean proof shows that the frontier contains the full image of every word of bounded length and that computed image membership agrees with the underlying DFA word action. Kernel reduction of two finite tests shows that every depth-11 image contains state 6 and every depth-16 image contains at least two distinct states. The same module checks the explicit words and the paths used for strong connectivity.

Run the [replay script](replay.sh) with Lean 4.19.0 on the path, or set `LEAN_BIN=/path/to/lean` when invoking `sh replay.sh`. It builds in a disposable directory. The [acceptance module](AcceptanceSharpSingular7.lean) checks the transition table, singularity, hypotheses, exact distances and theorem dependencies. The certificate uses `decide` with kernel reduction.
