# Lean coverage

The files use Lean 4.36.0 and its bundled standard library. No admissions, extra axioms or native computation shortcuts are used. These are partial formalizations. The general interpolation and graph theorems are proved in the paper.

From the parent of this directory, or from `anc/routing` in the extracted package, run

```sh
sh lean/verify.sh
```

This builds seven modules in a fresh directory with warnings treated as errors and runs `leanchecker`. [RCheck.lean](RCheck.lean) prints the axiom dependencies of 49 declarations. For a separate kernel check, install compatible versions of `leanexport` and `nanoda_bin` on the command path and substitute the folder printed by the first command.

```sh
python3 -B lean/recheck.py .build/lean.XXXXXXXX
```

This exports exactly the named roots with their dependencies and checks them in Nanoda, permitting only the standard `propext`, `Classical.choice` and `Quot.sound`. The script treats an unlisted axiom or a missing root as an error.

## Statements

* [Sites.lean](Sites.lean) proves the local symplectic identities, uniqueness of lifting through a deletion given an orthogonal direction and a witness for a nonzero restriction, preservation of isotropy under the slice, and the surjectivity needed for the remaining forms. The local layer lemma handles zero coefficients without restricting the local cycle pattern in that case.
* [Cube.lean](Cube.lean) evaluates the top squarefree coefficient of a polynomial of bounded degree by summing over the binary cube. Monomials are exponent lists. The proof works in any additive coefficient system with the stated characteristic-two identities. It also proves the zero-coefficient implication for a triangular quotient recurrence.
* [Special.lean](Special.lean) formalizes the last step of specialization. It takes the expansion of the derivative into group contributions and, per group, the bound and evaluation law for the order-$s$ coefficient of the quotient series. It uses the formal convolution with the denominator, whose constant is assumed to act injectively. It deduces that along a binary direction in some group the numerator has a nonzero coefficient.
* [Port.lean](Port.lean) proves connectivity of the terminal graph from the boundary label equations. Coordinate $j$ has odd boundary just at the root and $j$ when distinct. Any Boolean function constant along every link must be constant on all terminals.
* [Bypass.lean](Bypass.lean) uses the two different singled-out positions and the implication from solvable kernel equations to the two offered bits. It proves nonemptiness, at most one exceptional set at odd total, and the dichotomy at even total. It checks the formula for the bit change when the kernel vector is added.
* [Cover.lean](Cover.lean) proves the parity identity for the two kinds of turns, connectivity of the graph on indices in the form of constancy of any invariant bit, and the existence of a list of switches clearing any even list of defects. It takes as hypotheses that every nonempty even edge set meets a switch, and that agreement of the two indices on every edge implies global agreement. These are supplied in the paper by the graph construction and the connected double cover argument.

## Outside the formalization

The generic weighted interpolation identity, lifting the slice data to field extensions, the perturbation and coefficient comparison establishing the group expansion, and the passage from the incidence labelling to actual paths use the mathematical proofs. The complete kernel-to-bypass construction, the choice of the active subgraph, the cycle double cover theorem, the assembly of disjoint simple cycles and the circulant family are also outside these modules. The Python checks are separate from the Lean proofs.
