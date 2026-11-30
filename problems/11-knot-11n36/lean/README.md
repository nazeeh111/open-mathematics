# Lean verification scope

Use Lean 4.19.0. From this directory, run

```sh
lean -DwarningAsError=true -o VisibleCut.olean VisibleCut.lean
lean -DwarningAsError=true -o Alexander.olean Alexander.lean
lean -DwarningAsError=true -o Ribbon.olean Ribbon.lean
lean -DwarningAsError=true -o CapOrder.olean CapOrder.lean
lean -DwarningAsError=true -o LiftData.olean LiftData.lean
LEAN_PATH=. lean -DwarningAsError=true -o LiftFiltration.olean LiftFiltration.lean
LEAN_PATH=. lean -DwarningAsError=true Check.lean
```

The acceptance module checks the following concrete claims.

- Laplace expansion of the 13 by 13 reduced Alexander matrix built from the supplied band-target PD gives the monomial $t^7$. The kernel proves the coefficient list by reduction without axioms.
- The four-edge cut on the specified 11n44 shadow has six edges after adding the band crossing, for either placement of that crossing. Both edge counts are axiom-free.
- The 30 binary monic trial divisors of degrees one through four leave nonzero remainders for the Alexander polynomial of 11n36 modulo two. The kernel verifies the finite long-division test.
- The general order argument for a cyclic quotient of a group of order $d^2$, and the divisors of 67, imply the numerical restriction on a connected-sum cap once the filling homology calculation has been supplied.
- For every natural number $n$, $n^2\ne201$. The arithmetic proof uses the standard logical dependencies `propext` and `Quot.sound`.

The link table, interpretation of the PD and band surgery, Wirtinger presentation, Freedman disk theorem, Fox–Milnor theorem, isotopies and manifold constructions are outside these Lean statements. The smooth genus has no proof here. The modules contain no admissions or problem-specific axioms.

For an end-to-end proof one would need to connect the diagram to its knot
in the smooth 3-sphere, interpret band surgery as a smooth embedded saddle
in a collar, and prove either existence or nonexistence of the smooth
surface. A source search of the repository's available mathlib checkout
at `c44e0c8ee63ca166450922a373c7409c5d26b00b` found no matches for the
named four-genus, knot concordance, Fox–Milnor, or branched-double-cover
results under the terms searched. The decisive gap is mathematical:
the supplied disk theorem has a locally flat conclusion, and the Conway
target has a smooth nonsliceness theorem. A formal smooth proof cannot
be obtained by strengthening the cap hypothesis at this step.

## Floer filtration of the covering knot

The [exporter](lift_data.py) reads the explicit 26-crossing covering-knot
PD and verifies [the generator table](LiftData.lean) against
knot-floer-homology 1.2.2. It keeps the vertical differential over
$\mathbb F_2$ by selecting terms that lower Maslov grading by one. The
[Lean computation](LiftFiltration.lean) checks that this differential
squares to zero and respects the Alexander filtration. Sparse column
elimination gives rank 31 on 63 generators.

For $F_a$ spanned by generators of Alexander degree at most $a$ and
$B=\operatorname{im} d$, the inclusion-induced homology image has
dimension $\dim F_a-\operatorname{rank}(d|F_a)-\dim(B\cap F_a)$, with
$\dim(B\cap F_a)=\dim B-\operatorname{rank}(\pi_{C/F_a}d)$. The four
quantities computed are $(43,16,31,4)$ at $a=0$ and $(59,27,31,0)$
at $a=1$. Thus the image dimensions are zero and one. The integral
filtration is nested, so the first nonzero homology image occurs at
Alexander grading one, the definition of $\tau$ for the chosen PD.
Reflection changes the sign and preserves nonvanishing.

Lean checks these concrete eliminations and dimension values. The
identification of the generator table with the covering knot, the Floer
interpretation of its vertical complex, and the smooth homology-ball
genus inequality are supplied by the external computations and cited
theorems. There is still no formal proof of the smooth genus of 11n36.
