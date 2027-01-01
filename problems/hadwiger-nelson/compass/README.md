# Generating the constructible plane with unit circles

[Paper](compass.pdf) · [LaTeX](compass.tex) · [Lean theorem](CircleSeven.lean) · [Verification record](verification.txt)

Start with $(0,0)$ and $(1,1)$. At each round draw a unit circle about every point so far and adjoin every intersection of circles with distinct centres. Join **every** pair at distance one, including edges between points born in the same round.

| Round | Chromatic number | Reason |
|---|---:|---|
| 0 | 1 | The initial points are a diagonal apart |
| 1 | 2 | The unit square |
| 2 through 5 | 3 | A triangle and the [three-colouring certificate](fifth.bin.gz) |
| 6 | At least 4 | [Three consecutive forced equalities](CompassSixth.lean) contradict one unit edge |
| All sufficiently late rounds | 7 | [Constructible-field transfer](CircleTransfer.lean) and [OpenAI’s obstruction](../formal/) |

The [closure theorem](CompassClosure.lean) proves that the union is exactly the plane over the real constructible numbers. In particular, this one sequence contains every finite configuration with constructible coordinates. The Lean theorem that the chromatic number eventually equals seven has **no additional hypotheses**. It gives no numerical value of the first such round. No explicit finite seven-chromatic graph is claimed.

## Why pair probabilities matter

Round five admits a proper three-colouring. Yet if a random three-labelling gives equal agreement probabilities to equal distances, its unit agreement probability is at least $1/16$. A pair of equilateral triangles sharing an edge forces agreement of the two opposite tips unless one of five edges is monochromatic. Three such distances link the ends of a unit edge in round five. The [paper](compass.pdf#page=5) proves the bound and convergence of the analogous six-label tests using OpenAI's [finite tests theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Finite-tests-for-Euclidean-distance-colorings-December-9-2026/paper.pdf).

## Check the finite certificate

Run here with Python 3.11 or later. The second pass uses a C++17 compiler with signed 128-bit integers. No downloads are needed.

~~~sh
python3 -B fifth.py --both
python3 -B transfer.py
~~~

The [Python checker](fifth.py) proves the first five cardinalities $2,4,12,36,388$ and uses outward integer rounding to cover the fifth round by 82,952 boxes. It checks a label for each box and 192,168 candidate edges. The counts are for the cover. Extra boxes and extra edges are harmless. The [C++ checker](sweep.cpp) scans the same sorted boxes with a different distance bound and no buckets. It also checks that an incomplete input row and an invalid colouring are rejected. Both checks use the Python enclosures. Neither calculation is part of the Lean theorem.

The default [transfer script](transfer.py) reconstructs 39 sources, verifies the source archive and compressed patch and checks the saved axiom lists. It does not call Lean in this mode.

## Rebuild the formal proof

Use the [Lean 4.34.1 build of family 158](../formal/README.md#reproduction). The large certificate build is shared with the plane theorem. From this directory set the path below to its **existing** work directory, the parent of the generated `family158/` directory. Use a fresh output path for this step.

~~~sh
work=/absolute/path/to/build
source_dir="$PWD"
(cd "$work/family158" && lake env python3 -B "$source_dir/transfer.py" "$work/compass-proof")
~~~

[CompassDomain.lean](CompassDomain.lean) proves inclusion of the square-root closure in the union and transfers a six-colour obstruction to the increasing graphs using [finite compactness](../lean/FiniteWitness.lean). [CircleTransfer.lean](CircleTransfer.lean) obtains the very same stationary law that OpenAI excludes. [CircleSeven.lean](CircleSeven.lean) completes the proof. The statements printed by Lean use only propositional extensionality, classical choice and quotient soundness.

### Sources

The transfer script uses the [original family 158 inputs](../formal/family158.zip) under [Apache 2.0](../formal/LICENSE-OpenAI) and Sergi Galán's [constructible-field patch](https://github.com/decalion89/chromatic-number-of-the-plane/blob/cb660f322dce47a773f347d39818ffc46e6ca72c/lean/external/openai-five/fields/constructible.patch) under the [MIT license](LICENSE-Galan). It applies the patch to the spectral argument, updates module headers and uses a separate namespace so the original proof remains intact. Galán's [note](https://github.com/decalion89/chromatic-number-of-the-plane/blob/cb660f322dce47a773f347d39818ffc46e6ca72c/notes/six_over_fields.md) treats five colours. The construction here uses the resulting label field for six colours. This checks the constructible obstruction needed here. The general finite-test and convergence results are cited mathematical inputs to the paper.
