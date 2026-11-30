# Exact synthesis with closed reachability sets

The exhaustive searches give no counterexample on six states with at most three distinct letters, or on seven states with at most two distinct letters. These searches cover irregular transition tables. The exact six-state binary maximum is nine. An all-rank search found no distance above nine and found 69 branches of distance nine when the cutoff dropped to eight. The reverse-image verifier checked every reported branch. See [search output](binary-six-results.txt) and [verified words](binary-six-verified.txt). The [rank-three theorem](../../rank-three.md) supplies the case of minimum letter rank at most three. The seven-state binary maximum is twelve because the existing seven-state reference witness attains the verified upper bound. [Reference witness and independent verifier](../../search/) The unrestricted search on six states exhausts only the anchor intervals reported in the replay. It leaves the arbitrary-alphabet six-state case open here.

| States | Cutoff | Alphabet search | Canonical moving letters | Completed | Successful branches |
| --- | --- | --- | ---: | ---: | ---: |
| 5 | 7 | Binary control | 29 | 29 | 6 |
| 5 | 7 | Arbitrary alphabet control | 29 | 29 | 10 |
| 6 | 10 | Binary | 131 | 131 | 0 |
| 6 | 10 | Through ternary | 131 | 131 | 0 |
| 7 | 12 | Binary | 478 | 478 | 0 |
| 6 | 10 | Arbitrary alphabet, budgeted | 131 | 20 | 0 |

Branch counts can include relabelings of a witness and can count a witness in two different moving-letter intervals. The control cutoff is one below the conjectured bound. Every recorded control witness has distance exactly eight, including four ternary witnesses. Deleting any letter from one of those four destroys at least one automaton hypothesis. The reverse-image verifier also constructs an avoiding word and a reset word for each reported witness. See [search output](results.txt), [ternary search output](ternary-results.txt), and [verified words](verified.txt). The six-state ternary search checked 621,410,883 anchored triples after filtering each companion against its anchor.

## Coverage argument

Relabel the prescribed state as 0. Repeated transformations may be discarded without changing available state-set trajectories. A strongly connected alphabet on more than one state has a letter that moves 0. Enumerate all transformations of rank at least four that have no power of length at most the cutoff avoiding 0, and use each moving transformation up to conjugation by permutations fixing 0 as an anchor. Every candidate violating the bound has a relabeling in one of these anchor intervals. For each anchor, discard any second letter whose two-letter subalphabet already admits a short avoiding word. Breadth-first search tests avoidance by traversing the images of the full state set.

The binary mode examines every remaining pair for both hypotheses. The ternary mode also examines every unordered pair of companions compatible with the anchor. When the anchor and first companion leave a proper state set closed, a third letter must send some member out of that set. Full connectivity, short avoidance and synchronization are then checked for each surviving triple.

Arbitrary alphabets can be searched without specifying a number of letters. At a node, the required alphabet has no short avoiding word. If it is strongly connected and synchronizing, it is itself a witness. Otherwise at least one of the following obstructions is available.

- When strong connectivity fails, choose a state that cannot reach all states and take its set of reachable singletons. Any extension that becomes strongly connected must use a letter sending a member outside that closed set.
- When synchronization fails, some pair cannot be merged. If all pairs could be merged, iteratively merging two states in the current image would reset the automaton. Take the chosen pair's set of reachable two-element images. Any extension that can merge the pair must use a letter sending some member outside that closed set.

A possible repair is a letter that leaves the chosen closed set at some member. An extension satisfying both hypotheses contains at least one repair. Discard repairs that produce a short avoiding word with the required alphabet. Every viable extension contains a first remaining repair in the branch order. The corresponding child adds it to the required set and excludes earlier repairs while retaining all later repairs and non-repair options. Thus the unrestricted search can rule out an anchor interval when it exhausts it. It stops an interval when the node budget is reached. An uncompleted interval supplies no exclusion.

## Replay

Run `./replay.sh` with a C++20 compiler and Python 3. Add `--full` to repeat the six-state ternary run, which took about 51 seconds of CPU time. The search computes avoidance by forward image traversal, and the separate witness check computes it by reverse preimage traversal from the singleton target. Both tests use zero-based states, with transition destinations written `a`, `b`, and so on in the output. The exact six-state binary maximum uses all letter ranks. The other replayed runs restrict the minimum letter rank to four.

The command accepts state count, cutoff, minimum rank, mode and node budget per anchor. The rank parameter is an input to the finite search. The separate rank theorem is needed to infer a result for all ranks at the true cutoff. Binary and ternary modes enumerate explicitly with no node budget. The budget in arbitrary alphabet mode counts recursive nodes, separately for each anchor. The `conflicts` column counts short-word rejections while adding repairs in arbitrary alphabet mode and short-word rejections after the connectivity test for ternary candidates. The disconnected and nonsynchronizing columns summarize the failed hypothesis tests in binary and ternary modes and count terminal obstructions with no repair available in arbitrary alphabet mode.
