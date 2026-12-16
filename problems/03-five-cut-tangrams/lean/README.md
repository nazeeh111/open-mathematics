# Lean formalization of t(5) = 5

A Lean 4 formalization is included; its full build and axiom check have not yet been independently reproduced. The exact result is computer-checked by the Python and C++ computations replayed by [verify.sh](../verify.sh).

[ExactAudit.lean](ExactAudit.lean) states the result with the infinite-word quantifiers. There exists a word on `Fin 5` whose every prefix avoids every factor with a direct cut witness at budget five. For each natural `q < 5`, no word on `Fin q` has this property. [Exact.lean](Exact.lean) proves that five is least. [Sharpness.lean](Sharpness.lean) separately proves existence of a four-letter avoiding word of length 31.

## Reproduce

Use Lean 4.19.0, pinned in [lean-toolchain](lean-toolchain), Python 3 and the Lean standard library. From this directory run

```sh
python3 replay.py ExactAudit Sharpness
```

The driver calls `lean` or, where configured, `nstack-extra lean`. It builds the local import graph from source, writes object files and logs to `build/replay/`, and prints the final axiom audits. A full build of this formalization has not yet been independently reproduced. Set `--jobs 1` to run one Lean process at a time. The full certificate build is computationally substantial. The [C++ and Python replay](../verify.sh) gives a faster separate check (by the author).

The author's build reported the following axiom dependencies; this output has not yet been independently reproduced.

```text
'Tangrams.Audit.five_cut_alphabet' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## What the formalization is written to check

The descriptions below say what each file is written to establish; a full build has not yet been independently reproduced.

- [Cuts](Cuts.lean), [Witnesses](Witnesses.lean), [Tree](Tree.lean) and [Acceptance](Acceptance.lean) implement the direct cut definition, validate 955 literal witnesses and exhaust the canonical four-letter tree. The 4,045 node lemmas use four named covering letters. The proof handles a new letter by permuting the parameters and checks all four choices at each node.
- [SourceCount](SourceCount.lean) proves growth and existence of an infinite separated source on every alphabet of size at least seventeen. [SourceDistance](SourceDistance.lean) expresses the separation property on indexed infinite words.
- [Refinement](Refinement.lean) translates every direct cut witness into an actual tiling by disjoint paired blocks. [Upper](Upper.lean) proves the window sampling and distance transfer. [Window17](Window17.lean) verifies the concrete phase decoder. [Window17Acceptance](Window17Acceptance.lean) connects the five-letter output alphabet to the direct infinite-word definition.
- [Repeat17](Repeat17.lean) limits match length in a short factor. [RangeCoverConcrete](RangeCoverConcrete.lean) certifies the endpoint-parity enumeration. [MaskIndexData](MaskIndexData.lean) checks the packed lookup tables against the literal codebook. [Rectangles](Rectangles.lean) and [BoxTree](BoxTree.lean) justify excluding many intervals with one calculation. The [per-letter certificates](BoxRows/) collectively cover 151,833 eligible intervals in 272 ordered joins.
- [WeightedResidual](WeightedResidual.lean) proves that a separating position-weight assignment excludes every tiling with at most five pairs. The [integer certificates](certificates/residual-weights.tsv) discharge all 179 remaining distinct strings. [WeightDispatch](WeightDispatch.lean) verifies that all 241 residual occurrences are among those checked strings.

## Regenerate certificates

The checked-in Lean files suffice for replay. With a C++17 compiler available, run `./regenerate.sh` to regenerate the proposed dictionaries, cut witnesses, interval families and residual data. The scripts are outside the proof’s trusted base. [Residual data and provenance](certificates/README.md)

The eleven-letter source theorem used in the short mathematical proof is unnecessary for the formal proof. The formal route uses the seventeen-letter elementary construction throughout.
