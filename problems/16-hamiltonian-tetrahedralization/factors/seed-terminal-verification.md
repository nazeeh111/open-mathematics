# Lean verification of the two local port exclusions

The [boundary seed](traceable-boundary-example.md) has two copies of a 41-facet terminal disk and two copies of a 23-facet transit disk. The Lean checker derives vertex adjacency from the actual triangle triples in the [seed certificate](traceable-boundary-example.json). The vertices of these four graphs are facets in their exported order. Distinct facets are adjacent exactly when two primal vertices coincide.

The [summary theorems](../lean/SeedTerminalSummary.lean) exclude all 17 forbidden endpoint labels when the terminal disk is entered at local index 19 (source label 21), exclude every two-port transit of that disk, and force the port pair 15 and 20 (source labels 15 and 21) for any transit of the other disk. The same adjacency tables are verified on the second copy of each disk. The checker also derives the port lists for all four sites from their contacts with exterior triangles. The finite claims concern all spanning undirected paths in the edge-selection formulation: the ends have degree one, all remaining vertices have degree two, and the selected edges cross every nonempty proper vertex cut. In a finite simple graph these are the degree and connectivity conditions for a spanning path.

The [general Lean proof](../lean/SeedTerminal.lean) translates those conditions into necessary clauses for the chosen endpoint pair. The local degree rules for 2- and 3-valent vertices are checked by Boolean cases. Each supplied cut is checked to be nonempty and proper, and its clause lists the actual crossing edges. A reverse unit propagation (RUP) step proposes an additional clause. Assuming that its literals are all false, the checker uses the supplied earlier clause indices to force literals until one of the earlier clauses is false. The Lean proof shows that any satisfying assignment to the initial clauses would satisfy every added clause. Deriving the empty clause excludes such an assignment.

The [19 finite refutations](../lean/SeedTerminalProfiles.lean) contain 852 RUP steps. Ordinary Lean reduction checks the certificates. The [generator](seed-terminal-certificates.py) enumerates degree-constrained edge sets to select blocking cuts and uses CaDiCaL to generate RUP hints. Neither the enumeration nor the solver is part of the Lean trust base. For the local exclusions there is no assumption about the completeness of an external graph catalogue. Positive path witnesses, the assembly of the global seed, and its geometric interpretation are separate parts of the [seed argument](traceable-boundary-example.md).

From the problem directory, with Lean 4.19.0 and its bundled CaDiCaL on the path:

```sh
python3 factors/seed-terminal-certificates.py --output /tmp/seed-terminal-replay.lean
cmp /tmp/seed-terminal-replay.lean lean/SeedTerminalProfiles.lean
cd lean
lean -o SeedTerminal.olean SeedTerminal.lean
LEAN_PATH=. lean -j4 -o SeedTerminalProfiles.olean SeedTerminalProfiles.lean
LEAN_PATH=. lean SeedTerminalSummary.lean
```

The solver is needed only to regenerate the proof data. A different solver version may produce a different valid RUP proof. The displayed Lean commands check the distributed proof without invoking a SAT solver. The final command reported only `propext` and `Quot.sound` as axiom dependencies of each of the three summary theorems on Lean 4.19.0. Nazeeh Abdul-Hadi requested Lean verification of the research result. OpenAI Codex wrote the finite reduction, generated the traces and verified the local scope reported here.
