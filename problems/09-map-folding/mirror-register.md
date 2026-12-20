# Copying an unbounded number of independent choices with MV labels

For every $k\ge1$ there is a fully labeled $3\times(26k+4)$ map with $k$ triples of marked column comparisons in each half. Let $D=\{0,1\}^3\setminus\{111\}$. Reading the triples in the named coordinates, the relation between the two halves is exactly
$$
\{(s,s):s\in D^k\}.
$$
Thus one input admits all $7^k$ register states and every fold agrees at the two readouts. Setting the third bit of each triple to zero gives $2k$ independently selectable Boolean bits. There are no additional comparison constraints in the input. An even number of frames also permits arbitrarily many passes of the same register, as described below.

This proves identity copying. The [midpoint hardness reduction](column-logic.md#what-additional-input-would-yield-np-completeness) supplies a variable permutation of comparisons as extra input; this identity construction does not implement that permutation.

## Labels and readouts

Start with the width-13 type-2 [clause frame](column-logic.md). Its readouts $q_j=[A_j<C_j]$ at local columns $4,5,8$ realize exactly $D$. Build a bank of $k$ such frames, alternating the untransformed frame with its horizontal reflection and reversed layer directions. At each boundary direct all three hinges from the earlier frame to the later one. Read the marks in the transported convention: reversing the layer directions complements all three logical bits. This bank has width $13k$.

Prepend two columns to form a half of width $h_k=2+13k$. In the new columns' longitudinal boundaries, from left to right, prescribe rank comparison signs $(+,+,-)$ and $(-,+,+)$ in rows $A,B,C$. The transverse directions of the new columns are determined successively from the existing column to their right by the local odd-parity rule. These directions are encoded explicitly by the [generator](capped_mirror.py). Reflect the half horizontally to make the other half, transporting each internal directed crease. Across the central join prescribe $(-,+,-)$ in row order. Conversion to MV labels uses the original physical cell's checkerboard parity. The two physical hinges compared by a page test occupy the same side of the folded square as in [Morgan's layer-order model](https://erikdemaine.org/theses/tmorgan.pdf#page=10).

Equality is between comparisons in corresponding physical columns under reflection. If a local frame uses the complemented readout convention, both copies do so. The two-column exterior cap matters: a uniform center join alone does not generally force two independent folds of a frame to select the same state.

## Every diagonal state extends

There are seven explicit width-15 orders of the first frame with its left cap. Each is noncrossing, realizes its named state, and has its right boundary in row order $A,C,B$ from bottom to top. None of those three boundary ranks lies inside a private hinge interval on the page of the prospective right join. The [seven witnesses](capped_mirror.py) and [Lean certificate](lean/CappedMirror.lean) check those properties. Only the **inner**, frame-facing end of this capped prefix needs to be exposed.

Use the appropriate capped witness first and the exposed witnesses from the [clause bank](clause_bank.py) for the remaining frames. Concatenate the chosen local orders in physical frame order. Each boundary's two terminal triples occur in opposite row orders, so its three joining intervals nest. Exposure prevents a private interval from crossing a join. Joins incident at opposite ends of one interior frame lie on different pages since its width is odd. This constructs a half-stack for any tuple $s$.

In that stack replace each cell by its two mirror copies at consecutive ranks. Choose their internal order to reverse at each checkerboard step and to match the prescribed signs at the center seam. The copies of any private hinge nest, and distinct same-page hinges project to disjoint or nested intervals in the half. Physical reflection about the center sends longitudinal boundary $j$ to $2h_k-2-j$, retaining its parity. Each central hinge has consecutive endpoints. The full order is therefore a fold realizing $(s,s)$.

## Why a mismatched pair cannot fold

For an arbitrary proposed full stack, put a cell in *slice* $i$ if its column is $i$ or $2h_k-1-i$, counting inwards from the two exterior ends. Each slice has six cells, distinguished by row and half. Its pairwise rank comparisons give Boolean variables with $[u<v]=\neg[v<u]$ for distinct cells.

Use only constraints on at most sixteen consecutive slices. For each qualifying triple of cells forbid the two directed triangles of comparisons. Impose the actual directed hinges. For two directed hinges $(a,b),(c,d)$ on one page, forbid $a<c<b<d$ and $c<a<d<b$ whenever all four endpoints fit in a window. Each such forbidden order gives one clause of three negated comparisons. Separate the three physical center-seam hinges and their crossing tests from the other constraints. They enter only when the input terminates. Every full fold satisfies this relaxation. A rejection by the relaxation therefore excludes a physical fold.

A stage appends one thirteen-column frame to each half. The *live* clauses of a stage are newly completed noncentral constraints, assigned by their latest slice. Maintain an accumulated Boolean flag, initially false, updated by taking its OR with the XOR of each new marked left/right comparison pair. It is true precisely if a mismatch has occurred among the processed marks.

At a boundary $h_t=2+13t$ after an even number $t\ge2$ of frames, inspect only the flag and comparisons on slices $h_t-15,\ldots,h_t-1$. The [invariant certificate](guard_transfer.json.gz) is a Boolean circuit on those variables. It has 2,135 comparison nodes, one flag node and 27,240 two-input AND nodes; signed references supply negations. Its root is node 29,377, with the constant true numbered 1. The SHA-256 of the compressed file is `f5b7afa4038cec34e43c4b002928257884da2f950a85fc1a1c37788765c42cf5`. It was found by Craig interpolation of finite SAT proofs. Verification uses the saved circuit directly.

Let $I$ mean the circuit output, and let $H$ be the live clauses wholly supported on the fifteen retained slices. These history clauses hold for actual folds regardless of the circuit. The [verifier](guard_transfer.py) checks the following by refuting the negation of each statement.

| Obligation | Statement | CNF clauses |
| --- | --- | ---: |
| One frame | Live and terminal constraints exclude a true final flag. | 240,566 |
| Initialization | The first two live frames and flag equations imply $I$. | 992,685 |
| Induction | $I$, $H$, and the next two live stages imply $I$ at the translated boundary. | 1,745,054 |
| Even termination | $I$, $H$, and the actual even center conditions exclude a true flag. | 322,272 |
| Odd termination | $I$, $H$, one more live stage and its actual center conditions exclude a true flag. | 992,933 |

The two-stage period is 26 slices. The internal frame directions repeat after two frames, the translation preserves longitudinal page parity, and reflecting the right arm preserves its longitudinal pages. The seam has page $(h_t-1)\bmod2$. Once the exterior cap is past the fifteen-slice history, a live stage uses only this periodic pattern. In particular, the history at $t=2$ begins at slice 13, clear of the cap. The code additionally checks equality of translated stage templates. Termination does **not** assume any constraints from a future frame. For any full fold, restrict its comparisons to each stage in turn. Initialization and induction give $I$ at every even boundary. The appropriate termination obligation (or the separate one-frame base) forces the final flag false. This proves agreement for every $k$, without extrapolating from a finite list of grid widths.

## Multiple passes

For even $k\ge2$, append to the half another two-column cap, the reflection **and rank reversal** of the left cap, including its join with the frame. Call this width-$m=13k+4$ module $H_k$. Its directed pattern is unchanged by reflection followed by rank reversal, because reflection exchanges even- and odd-indexed frames. Use the capped witness for both end frames, transporting the last one by reflection and rank reversal; its exposed side now faces inwards. The intervening frames use their ordinary exposed witnesses. Consequently every register assignment still extends in the half. No exposure at the true exterior cap columns is needed.

For $H_k$ followed by its direction-preserving physical mirror, initialization and the two-frame induction are unchanged. Only termination changes. At the even boundary add the last two cap slices (which have no readouts) and the actual center seam. There are two possible seam phases, with signs $(-,+,-)$ or $(+,-,+)$. With either one, $I$ and the history exclude a true flag under those constraints. The verifier checks two more UNSAT obligations, each of 425,448 clauses. This verifies both directions of use: reversing all rank directions converts a mirror-then-unreflected pair into an unreflected-then-mirror pair, preserving equality of comparisons. Reflection permutes the marked column set and takes each mark to its counterpart in the reversed frame sequence.

Place any $p\ge2$ passes along the sheet in alternating physical orientation, taking each internal crease direction from its base copy. For the explicit construction, let $c$ be the local base column at the join; it alternates between $m-1$ and 0. Direct the seam from pass $i$ to $i+1$ in row $r$ exactly when $r+c-(m-1)$ is odd. Every adjacent pair is one of the two verified orientations and seam phases, so restriction of any full folding forces its two readouts to agree. Agreement propagates through all passes.

For simultaneous attainability take a single valid order of $H_k$. Replace each base cell $(r,c)$ by its $p$ copies in increasing pass index when $r+c-(m-1)$ is odd, and in decreasing index otherwise. Corresponding copies of a private hinge nest because the two base endpoints use opposite copy orders. Distinct same-page private hinges retain their disjointness or nesting under projection. Each joining hinge is inside one group of copies and connects consecutive ranks there. This constructs a full $3\times p(13k+4)$ folding for every $s\in D^k$. The [generator](mirror_bank.py) emits the actual labels, readouts and optional layer order.

## Reproduction and verification scope

Run the following from this folder, supplying a local CaDiCaL executable if it is not on the path.

~~~sh
python3 capped_mirror.py --witness-only
python3 mirror_bank.py --check
python3 guard_transfer.py --double-cap --solver /path/to/cadical
~~~

For independent LRAT replay use the [Lean checker](lean/CheckGuardLRAT.lean). With Lean 4.19 and its C compiler wrapper on macOS:

~~~sh
mkdir -p lean/.build
lean -c lean/.build/check_guard_lrat.c lean/CheckGuardLRAT.lean
leanc -O3 -Wl,-no_data_const -o lean/.build/check_guard_lrat lean/.build/check_guard_lrat.c
python3 guard_transfer.py --double-cap --solver /path/to/cadical --lrat-checker lean/.build/check_guard_lrat
~~~

On platforms that do not use the macOS linker, omit `-Wl,-no_data_const`. The checker verifies the generated CNFs against LRAT proofs from CaDiCaL. Its soundness theorem uses Lean's standard LRAT soundness result. All seven obligations were replayed this way. This is execution of a proved checker; the physical-to-CNF translation, its periodicity argument and the all-length induction are written mathematics. The seven explicit capped stacks, their directions, noncrossing, exact projections and inner-boundary exposure are separately kernel-checked with no axioms. No general polynomial algorithm or hardness classification follows from the construction.

**Routing limit.** Mirroring a half with unchanged directed data always permits a synchronous double of each of its valid stacks. Hence such a mirror cannot force a specified nonidentity permutation on freely selectable coordinates when the interface uses the fixed reflected readout positions: a synchronous choice differing on the exchanged coordinates is a counterexample. Renaming ports or adding more identical read passes does not implement a physical switch. The later [NP-completeness proof](grid-hardness.pdf) implements comparisons on a common permutation without requiring that particular switch.
