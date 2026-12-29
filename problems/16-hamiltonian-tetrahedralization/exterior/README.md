# One insertion and the visible edge fan

[Preprint](../exterior-loss.pdf) · [Source](../exterior-loss.tex) · [arXiv source archive](../exterior-loss-arxiv.tar.gz) · [Lean 4](ExteriorLoss.lean)

One new vertex sees two triangular facets of the old hull. Call the old
cells on their common edge the fan. Even replacing that whole fan for
free can leave a linear cost. On `9k + 27` vertices the minimum loss
outside the fan is `k`, the minimum total loss is `k + 1`, and the
minimum number of geometric flips from placing is `k`.

The construction in Theorem 1.2 allows different lengths `L` and `R`
at the two ends. It gives both unrestricted minima and the minima when
the final mesh must retain every old fan cell. The old dual has treewidth
two and a unique spanning path up to reversal. Both polytopes admit
Hamiltonian meshes. The general existence question in TOPP 29 remains open.

## Exact replay

Use Python 3.10 or later with its standard library and assertions enabled.
From the problem directory run

```sh
python3 -B exterior/check.py
```

The expected output is

```text
L=1 R=1 vertices=36 determinants=58905 blocks=4 old=61 left=64 right=64
L=1 R=2 vertices=44 determinants=135751 blocks=5 old=76 left=79 right=80
L=2 R=2 vertices=45 determinants=148995 blocks=5 old=77 left=81 right=81
L=3 R=1 vertices=52 determinants=270725 blocks=6 old=91 left=96 right=94
L=1 R=3 vertices=52 determinants=270725 blocks=6 old=91 left=94 right=96
L=3 R=3 vertices=54 determinants=316251 blocks=6 old=93 left=98 right=98
```

The program constructs all six instances and verifies every quadruple
determinant, both hulls, visibility, the old order and its uniqueness up
to reversal, and the width-two decomposition. It checks each flip, all
intermediate meshes, the two final orders, and the exact cells lost.
It tests mesh boundaries against the hull, checks total volume and excludes
pairwise conflicts using affine circuits. At each cut it independently
recovers the possible cells at the cut vertex by testing conflicts with
the seven retained exterior cells. The local degree restrictions are
also enumerated. The lower bounds over all meshes are proved in the
paper. There is no enumeration of all meshes of these polytopes.

The two stored examples are [equal](chains-1-1.json) and
[unequal](chains-3-1.json) chains. Replay compares the entire stored files
byte for byte with the checked construction. To print a fresh checked
instance on standard output, run

```sh
python3 -B exterior/check.py --emit 3 1
```

The two integers are the chain lengths. The program uses
`b = max(L, R) + 3`, `m = 6b + 2` and tries the integer choices in
Section 6. Those choices are certified only for the tested instances.
The general proof chooses each sufficiently large integer separately.

## Reading the data

The entries of `points` are integer homogeneous representatives
`[A, C, h, t]`. Divide all four entries by `A + C + h - t` for the chart
in the paper. The labels `r0` through `rm` index the two rows, with
`rm` denoting the point called `d` in the paper. Labels starting with `z`
give the extra pairs. Labels starting with `l` and `s` give the left
and right chains, respectively.

Each cell is the sorted list of its four vertex labels. The old hull
uses all labels except `p`. Its mesh is ordered in `old_path`. Append
the two cells of `placed` to form the initial mesh of the enlarged hull.
Both the `left` and `right` branches start at that same mesh. For each
entry in `flips` remove its two `old` cells and insert its three `new`
cells. The corresponding `new_path` lists the resulting mesh in traversal
order. The left branch keeps the entire fan.

## Lean verification

With Lean 4.19.0 and its standard library, from the problem directory run

```sh
lean -t0 -s 40000 -j1 -DwarningAsError=true exterior/ExteriorLoss.lean
```

The seven printed axiom lists use only standard Lean axioms. The file
proves parity for threshold crossings in any list of levels, the local
three-row obstruction, the two-row forced empty cut, the impossibility
of visiting levels between two thresholds crossed on exactly the same
steps, and the arithmetic bound on damaged blocks. The geometric
realization, the classification of possible cells, the translation from
dual paths to the degree equations, and the full theorem are written
proofs. The Python replay and its sample coordinates are outside Lean.
