# Reproducing the pallet-loading results

[Paper](pallet.pdf) · [Source](pallet.tex) · [Source archive](pallet-arxiv.tar.gz) · [Scope and references](prior-work.md) · [Lean](lean/)

## The five inputs

Give the board width $A$, board height $B$, tile sides $a_0,b_0$ and count $n$ in that order. All are positive integers. Decimal, `0b` binary and `0x` hexadecimal are accepted. Only the Python standard library is needed. Python 3.10 or newer supports the test suite.

```sh
python3 classify.py 0b100110 0b100101 0b1000 0b111 0b11001
python3 classify.py 531 124 13 24 211
python3 classify.py 165 132 9 13 186
python3 classify.py 14 13 3 4 15
python3 -m unittest -v
python3 profile_gap.py
```

[The dispatcher](classify.py) prints JSON. `YES` and `NO` are conclusions on the original inputs. `UNKNOWN` means that the implemented arithmetic tests have run out. A missing witness alone never gives a negative answer. A `null` witness on a positive answer indicates an arithmetic test whose proof supplies the construction, such as the large-board theorem.

- Divide by $g=\gcd(a_0,b_0)$ and floor the two pallet lengths. A separating inequality persists when both lower endpoints are rounded down, since the scaled tile length is integral. Conversely multiply a normalized solution by $g$.
- The dispatcher also shortens each wall length to its largest nonnegative filling sum. This optional second reduction uses the longest paths in the two orders of chosen separations, as in [the period proof](phase-peeling.md). `board` gives the dimensions after both steps. The individual verifiers accept solutions of a smaller board inside the original normalized one.
- A grid records its lower-left corner, tile width and height, column count and row count. A surplus is allowed. Select any $n$ tiles. The comparison with $n$ is arithmetic and the verification does not allocate the selected tiles.
- Verifiers take the original input together with the specified typed certificate. A compressed prescription is accepted through its parameter checks and the proved construction, with no externally provided loop body. The file `panel_replay.py` and finite test helpers deliberately reconstruct selected layouts for an additional check.

## Examples with exact positive and negative checks

| Original input | What is checked |
| --- | --- |
| `38 37 8 7 25` | The cyclic array $(R,T,N,D,M,C_0)=(2,3,8,7,8,7)$ covers 1,400 cells. Exactly six are missing. |
| `531 124 13 24 211` | The Euclidean exchanges save a full width period of 312. [An independent layout](test_cyclic.py) gives 12 grids with the same count and 12 uncovered cells. |
| `165 132 9 13 186` | Two staggered bands save 234 units of width. The four gaps have total area 18. The corresponding count 54 on width 48 is impossible. |
| `14 13 3 4 15` | Both lengths have a unique filling sum. The sign and array tests exclude waste two. A signed covering exists, as shown by the [earlier counterexample](separated-vacancies.md). |
| `18 13 2 5 23` | The bar bound permits the count. The exceptional case in Theorem 8.1 excludes it. Twenty-two tiles fit. |
| `32 22 4 5 35` | A useful limitation of the dispatcher. The [separate integer obstruction and fractional witness](fractional-gap.md) settle this instance. |

The following code checks directly against the five supplied numbers. The cyclic construction uses only six integers. For a large index one can call `grid_at` without iterating to that index.

```python
from bands import one_dimension, verify_bands
from classify import verify_recursive
from cyclic import decide, verify_array
from defect_family import construct, verify

example = (38, 37, 8, 7, 25)
z = decide(*example)
assert verify_array(*example, z)
assert not verify_array(38, 37, 8, 7, 26, z)
print(z.grid_at(4, 4, 8, 7))

case = (165, 132, 9, 13, 186)
witness = one_dimension(*case)
assert verify_bands(*case, witness)
assert not verify_bands(165, 132, 9, 13, 187, witness)

tree = construct(128)
root = tree.parts[-1]
tiles, waste = verify(tree)
assert waste == 2**128
assert verify_recursive(root.width, root.height, tree.a, tree.b, tiles, tree)
assert not verify_recursive(root.width, root.height, tree.a, tree.b, tiles+1, tree)
```

## Why verification stays short

| Representation | Soundness and completeness | Reproduction |
| --- | --- | --- |
| Grid list | Homogeneous bounding rectangles have no overlapping interiors iff the tiled grids do not overlap. Theorems 1.2 and 1.3 give separate existence bounds. One or both bounds can be exponential in the input bits. | [Verifier](cyclic.py) · [Sweep tests](test_sweep.py) |
| Earlier recursive certificate | Each part refers only to earlier parts. Check sizes, pairwise separation and area equality at a parent, then aggregate counts. The root is compared to the board, tile sides and count. Complete for the [constructed family](separated-vacancies.md). | [Construction](defect_family.py) · [Input binding](classify.py) |
| Cyclic array | A periodic binary word fixes all corners. Section 9 proves containment and separation for arbitrary indices. Counting across residue classes proves necessity under the two representation and waste promises. | [Verifier](cyclic.py) · [Tests](test_cyclic.py) |
| Bands | Tests on the parameters determine the exchanges. Equal subtractions are encoded by one Euclidean quotient. The staggered version uses two indexed sequences. Section 10 proves the exact scope of the upper and lower bounds. | [Verifier](bands.py) · [Tests](test_bands.py) |
| Large board | Two numerical inequalities give room for the geometric construction. The verifier checks those inequalities and the two bar bounds with the area congruence. Rank and selection on arithmetic progressions also allow inspecting one transition. | [Arithmetic](large.py) · [Finite geometric compiler](panel_replay.py) · [Tests](test_large.py) |
| Strips and side two | The residue flow gives a five-grid optimum for strips, extended to seven grids for affine capacities. Explicit optima and two parity exclusions cover normalized side two. | [Strip](strip.py) · [Triangle](triangle.py) · [Side two](two.py) · [End-to-end tests](test_classify.py) |

The existence bounds in Theorems 1.2 and 1.3 yield parameterized algorithms via fixed-dimensional integer programming. The dispatcher does not enumerate those integer programs. [The sweeps](sweep.py) start with a packing. [The original frontier solver](frontier.py) gives an exact alternative for small numerical heights.

The test suite uses a separate first-empty-cell recursion on small inputs. It permits a hole in the current cell and both tile orientations. It also checks deliberate damage to certificates, scaled and transposed inputs, and cases with hundreds or thousands of bits. The large-board replay checks rectangles by a sweep through their edges, including prescribed gaps. One sample with $2\times3$ tiles and sides $6\,000\,000\,000\,005$ and $60\,000\,000\,001$ has three panels with two turns and waste five. The test with a 511-bit short tile side samples a stream with more than $2^{500}$ transitions, without generating the stream. In the band tests a quotient $2^{520}$ is handled without walking through it. These checks test the implementations. The manuscript supplies the universal arguments.

## Formal boundary and independent review

[Build instructions and theorem dependencies](lean/README.md) use Lean 4.19.0 and the pinned Mathlib revision. [`Acceptance.check_array`](lean/Acceptance.lean) spells out the real-coordinate inequalities. [`Acceptance.original_array`](lean/Normalize.lean) proves the equivalent statement on the original dimensions, with the arithmetic promises after scaling. Both sides quantify orientations. The arithmetical side uses eight natural numbers. The paper reduces the search to two signed cases using coprimality and modular inverses. That search, bit complexity, the second waste promise, one-axis extensions and other new theorems are outside Lean. The checked dependency reports use only `propext`, `Classical.choice` and `Quot.sound`.

Separate fresh-context automated reviews examined the geometry, group equation, numerical thresholds, phase connections, sweeps, strip and side-two optima, array criterion and width savings. These were bounded reviews, with no claim of human refereeing. They prompted the following checks and corrections.

- The remaining horizontal margin in the large construction alternates residues at turns. An odd number of panels leaves a divisible margin on entry to the last panel. The transition definition now requires least-residue gap lengths. The lower-bound argument tracks changes modulo the long tile side.
- Shortening a planar group equation uses collars before capping level circles. In the phase connection each rebuilt tile is charged to the interval containing its start. The list-size estimates include the crossing columns.
- The second sweep needs only the preserved starts of the former horizontal tiles. The waste estimate charges each partial bar grid against the larger pallet dimension.
- The additional one-axis constructions now cover the separately checked 19-by-14 and 531-by-124 layouts. The staggered case gives explicit clearance inequalities for both signs and a large on-promise test with both choices of the moving band.

Nazeeh Abdul-Hadi selected the problem, directed the work toward compressed certificates with two large dimensions, and specified verification and publication requirements. OpenAI Codex developed the arguments, performed the literature searches, wrote the text and software, executed the formalization and tests, and carried out the independent automated checks. See [prior work](prior-work.md) for credits and the distinction from earlier results.

## Rebuild the submission

The [archive](pallet-arxiv.tar.gz) contains one `amsart` source with an inline bibliography and TikZ figures. With a TeX installation providing the packages in its preamble, run these commands in the problem folder.

```sh
out=$(mktemp -d)
tar -xzf pallet-arxiv.tar.gz -C "$out"
cmp pallet.tex "$out/pallet.tex"
(
  cd "$out"
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode pallet.tex || exit 1
  done
)
```

The distributed PDF was built from a fresh extraction, with shell escape disabled, and rendered for visual review page by page. Font embedding and cross-references were checked. Local PDF metadata may differ on another TeX installation.
