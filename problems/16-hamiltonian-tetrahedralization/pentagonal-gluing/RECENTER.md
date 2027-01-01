# A neighboring center

[Recenter.lean](Recenter.lean) proves the path argument for the change of center. It uses Lean 4.19.0 and the standard library.

```sh
lean -t0 -s 40000 -j1 -DwarningAsError=true Recenter.lean
```

The ten dependency reports use at most propositional extensionality, classical choice and quotient soundness. There are no proof holes or added axioms.

## Statement and inputs

The edge relation is symmetric. A vertex is **near** a center when they agree or are joined by one or two edges. A red site is exactly two steps from the original center. The other sites outside this neighborhood are blue.

The input records are local data from the proof.

* `Ring` numbers the red polygon corners from zero. Consecutive sides have the same opposite green site except at the five marks.
* `Dissection` numbers the nodes of the dissection path from 0 to its length. The owner of a polygon side is the node incident to it. Each path edge has two red ends. These are the endpoints of a red chord, or the vertices opposite a blue edge. Each chord occurs as such a cut, and a blue node is adjacent to the red ends of each incident cut.
* `Fan` encodes the walk between neighboring side owners at a red corner. Read the link inside the polygon. Record each blue neighbor and each all-red triangle in order. Two successive blue neighbors are joined by a blue edge facing the corner. When a red chord separates consecutive records, its endpoint is that corner. Thus every step traverses a cut ending there. A constant walk is allowed.
* `leafRuns` includes the singleton case. Otherwise number the polygon starting at the first interior mark of one leaf. The last interior mark of that leaf and the two extreme interior marks of the other leaf occur in that order. The four sides just inside the runs have the corresponding leaf as owner.

The passage from the original sphere to these records is in the written proof. In particular the identification of the dissection as a tree and of its nodes in path order is outside Lean. The lemma `atMostTwo` checks the counting argument for distinct pairs of internal marks assigned to the leaves.

## Conclusions

The proof finds a gap between runs of marks. Its sides have a common green neighbor. For each cut, a walk missing it cannot change sides of the cut, so the gap meets that cut. In particular all blue sites are reached within two steps of this neighbor, and no red chord survives in the new residual graph.

The theorem `moveCenter` labels the remaining vertices injectively by natural numbers, with every edge joining consecutive labels. This embeds the graph into a path. The theorem `unselected` also excludes the new center from an independent selected set containing the original center. It proves that every nonempty induced subgraph of the remaining graph has a vertex of degree at most one. No geometry, tetrahedra or other aperture cases enter these statements.

## Optional incidence check

With [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/) available, run

```sh
python3 -B path_inputs.py /path/to/plantri
```

The script reconstructs the path data and checks the labeled edges for all 332 qualifying choices of a degree-five center among 930 five-connected sphere triangulations through 22 vertices. The numbers at path lengths zero through six are 12, 18, 30, 64, 141, 65 and 2. Both choices of arc occur. This is an independent finite check. No output from it is used by Lean.
