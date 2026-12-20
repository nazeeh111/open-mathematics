# Tests and witnesses

The unicyclic theorem has a proof without a computer. These examples and finite consistency checks supplement the argument. Use the Python 3.10 or newer standard library with assertions enabled. From the directory containing `checks/` and `lean/`, run

```sh
python3 -B checks/examples.py
python3 -B checks/audit.py
python3 -B checks/paired.py
python3 -B checks/lift.py
```

## Triangle-free examples

[examples.json](examples.json) gives one layer bit for each edge in the two graphs of Section 6. Vertex labels start at zero on the bipartite part. On the unicyclic part, number the path vertices by the order of the five positions, then by distance from the root. The unbranched position of the smaller example is last. Vertex labels on this part start at the size of the bipartite part.

1. Read edges within the bipartite part first, following the cycle from zero in increasing order, including its closing edge, or traversing the three paths from 24 to 25 in increasing order of their interior labels.
2. At each vertex of the unicyclic part in increasing order, read the edge to its child if it has one, then its spokes in increasing order of the other end.
3. Read the five cycle edges starting at position zero in increasing cyclic order, including the closing edge.

[examples.py](examples.py) constructs the graphs from incidence lists. It checks the hypotheses, all deletions of at most two vertices and the first obstruction on the given partition. It reads the edge bits, checks both degree sequences and propagates bipartition colours on every component, without importing the finder. Flipping a single layer bit must fail a degree test.

[find.py](find.py) uses direct dynamic programming on each rooted tree for the possible layer and bit at its parent edge. It tries the four states on each successive cycle edge and fills the two connected shores using spanning trees. To compare the generated output without replacing the witnesses, use

```sh
python3 -B checks/find.py | diff - checks/examples.json
```

The finder is only for these two examples. No conclusion in the article depends on its completeness.

## Separate mathematical checks

* [audit.py](audit.py) computes the allowed boundary states from the degree and bit constraints. It compares all 64 ordered branch triples with the propagation rules and all 16 ordered pairs at a position with the cycle rules. It composes the four-state relations to closure, checking the cycle claims with the parity and switching information in the program. It also tests the two-form lemma on all labelled simple 2-connected graphs of orders three through six.
* [paired.py](paired.py) compares direct branch feasibility to the parity formulas for the generated rooted shapes and spoke pairings of orders four and six. Every assignment of the two bits at each paired vertex is represented, using one bit per assignment in the parallel calculation.
* [lift.py](lift.py) constructs four examples with triangles. It shows the constant-zero choice fails, supplies the indicated switches, extends across the exterior and checks the complete layer assignments.

The three supplementary programs originated in a fresh Codex review of the proof. The verification record distinguishes these checks from the formal claims and from the theorem.
