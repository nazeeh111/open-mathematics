# Distinct ternary stabilizer branches on the Steane seed

Consider the seven-quhex state
\[
|\psi\rangle=\tfrac1{\sqrt2}\bigl(|0_L\rangle|g_0\rangle+
e^{i\theta}|1_L\rangle|g_1\rangle\bigr)
\]
with the Steane binary basis and ternary stabilizer branches. This check deals with branches having different ternary Pauli stabilizer subspaces. For every viable such pair in the two ternary AME stabilizer classes of the catalogue, the errors supported on at most three quhexes span the entire seven-quhex Hilbert space. In particular, the pair cannot serve as one conditional state of an eight-quhex AME. The argument allows arbitrary relative phase and arbitrary orthogonal conditional states on the remaining branches.

## Classifying the possible pairs

On a Fano triple, binary logical \(Z\) distinguishes two disjoint branch supports and logical \(X\) makes the retained off-diagonal operator nonzero. Therefore both ternary reductions must be maximally mixed there, and their cross reduction must vanish. On a triple outside the Fano plane, the two binary diagonal reductions are identical and maximally mixed, and the cross reduction vanishes. The average of two ternary stabilizer marginals can equal the full mixed state there only if each is fully mixed. If neither is full rank then each has rank at most \(9\), and their sum has rank at most \(18<27\). If a stabilizer marginal is already full rank it is maximally mixed, forcing the other one to match. Thus both branches must be ternary AME(7,3) states.

On the four-site complement of a Fano triple each ternary branch has a single nonzero projective stabilizer line supported there. The diagonal reductions on those complements are proportional to the rank-27 projectors onto the corresponding Pauli eigenspaces. The cross reduction on the Fano triple vanishes precisely when these projectors have orthogonal ranges. Distinct Pauli lines give projector overlap \(81/9\), by the Pauli trace identities. The two branches must therefore share the line and give it distinct eigenvalues.

Use a common local Clifford and a Pauli translation to put the first branch in a catalogue graph basis with trivial graph character. Let \(W\) be the span of its seven projective Fano-complement lines. The same transformation on the second branch preserves the equations and locality. The input table `seed_inputs.txt` includes all 30 Fano placements for each of the two classes. In each class, 16 placements have \(\dim W=7\), leaving only the first branch's stabilizer subspace. The other 14 have \(\dim W=6\). The extension quotient \(W^\perp/W\) is a symplectic plane over \(\mathbb F_3\), so its four projective lines enumerate every Lagrangian extension of \(W\). The numbers of triples on which the extensions fail are \(0,0,2,6\) for every rank-six placement. The second passing extension is the graph of \(\Gamma'=\Gamma+\kappa hh^{\mathsf T}\), where \(h\) spans the annihilator of the seven graph normals, and \(\kappa=1,2\) on catalogue classes 0 and 1 respectively.

By conjugating both branches with a Pauli in the first graph stabilizer, the graph character \(c\) of the second branch can be shifted by any multiple of \(h\). Such a conjugation fixes the first branch up to phase and may change the relative phase. Taking the first nonzero \(h\)-coordinate to equal one, choose \(c\) to vanish at that coordinate. This gives 32 admissible character classes for each of the 28 rank-six placements.

## Exact error-span propagation

For the first and second graph bases, group their ternary labels into cells indexed by \(\mathbb F_3^7/\langle h\rangle\). In each three-dimensional cell, the three graph characters differing by \(h\) form an orthonormal triple. The first and second graph triples are mutually unbiased in the cell. They are eigenbases for the two different logical Pauli lines of the shared symplectic plane. In particular any three distinct dictionary vectors drawn from the two triples span the cell. When two are from one triple and the third from the other, the latter has a nonzero component along the omitted vector.

A binary error label records the quotient of its shift modulo the simplex code and its phase character on that code. The two Steane branches have binary labels differing by the logical shift. For a ternary Pauli \(X^xZ^z\), the two graph labels are \(z-\Gamma x\) and \(z-\Gamma x+c-\kappa h(h\cdot x)\). Their cells differ by \(c\) modulo \(\langle h\rangle\). The binary logical shift and this ternary translation partition the cells addressed by the error edges into six-cycles. A weight-at-most-three Pauli error gives a two-term vector on an edge. The phase ratio of the terms is the original relative phase times a cube root of unity times the binary phase sign \((-1)^{\operatorname{wt}(z_{\rm bit})}\). Two errors with the same endpoint labels and opposite binary signs have distinct phase ratios and isolate both endpoint vectors.

The verifier enumerates the Pauli errors on each triple, starts with these isolated vectors, and propagates two exact implications. Knowing one endpoint allows the other to be isolated by subtraction. Knowing three distinct dictionary vectors in a cell gives all six. All 896 cases fill every cell, for dimension \(128\cdot729\cdot3=279936\). The verifier does not need the cube-root phases to show this lower bound on the span.

An eight-party AME extension would force any other eighth-site conditional vector to be orthogonal to the errors supported on each triple applied to the chosen seed. This follows from the off-diagonal blocks of each four-site maximally mixed reduction containing the eighth site. The full error span excludes even one such vector.

## Replay

The input table digest is `eb5b266a1fd220333c66325b4a9998ae2833b7a6ab4bb4626b40c3cd3d3bb097`.

```sh
python3 -B seed_pair.py
c++ -O3 -std=c++17 seed_pair.cpp -o /tmp/ame25-seed-pair
python3 -B seed_pair.py --extension-inputs | /tmp/ame25-seed-pair
```

The first command verifies the four-extension classification. The second verifier prints graph class, placement, selector count, full-span count and minimum attained span.
