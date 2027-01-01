# Visibility and Hamiltonian paths through tetrahedra

[Paper](../visibility.pdf) · [LaTeX](../visibility.tex) · [Standalone source archive](../visibility-arxiv.tar.gz)

The fourteen sites are the six axial points at distance five and the eight triples of signed twos. A step is forward if its departing cell is on the viewpoint's side of the shared triangle. For a parallel view use the sign of the inward normal dotted with the viewing vector. Ties are excluded. Only consecutive steps need to point forward.

**A forward path covers at most 47/48 of the volume.** The bound holds across all vertex-only meshes of this solid and all viewpoints. In each of the four maximizing orders up to symmetry, one flip gives a Hamiltonian path with one backward step. The same labeled facets admit nearby realizations with a fully forward traversal. The solid satisfies the unrestricted requirement in [TOPP 29](https://topp.openproblem.net/p29).

## Reproduce the result

Use Python 3.10 or newer, C++17 with Clang or GCC and Lean 4.19.0 with its standard library. Keep assertions enabled. The Python programs need no external packages. Run in this directory.

```sh
python3 -B example.py
python3 -B limit.py
lean -j1 -t0 -s 40000 -DwarningAsError=true ViewShelling.lean

scratch=$(mktemp -d)
for checker in paths independent
do
  c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Werror "$checker.cpp" -o "$scratch/$checker"
  "$scratch/$checker" > "$scratch/$checker.log"
  grep -E '^(Order|[0-9]+ )' "$scratch/$checker.log" | LC_ALL=C sort > "$scratch/$checker.rows"
done
cmp "$scratch/paths.rows" "$scratch/independent.rows"
python3 -B example.py "$scratch/paths.log" "$scratch/independent.log"
```

Each search prints 25 length rows giving the length, number of ordered paths and maximum weight, plus four lines beginning with `Order`. The weight is six times the volume. A number in an order is a vertex mask. For instance, 533 is the sum of powers of two with exponents 0, 2, 4 and 9, hence the cell 0249. The labels A through D in the paper are sites 10 through 13.

## Two exhaustive checks

[paths.cpp](paths.cpp) tests pairs by separating planes and generates all candidate rays by triple intersections. [independent.cpp](independent.cpp) tests pairs by signed affine dependences and clips the viewpoint cones one plane at a time. Both work in the sector obtained by sorting the absolute values of the three coordinates. Perturbing off unused planes and taking a distant view for strict parallel signs preserve the requested steps.

Each program requires the prescribed order to satisfy all of the following conditions.

- Every cell is one of the 878 positive tetrahedra on the input sites.
- Pairs of cells meet in precisely the convex hull of their common vertices, possibly empty.
- Each step crosses a whole triangle and retains at least one possible viewpoint among the 3,530 chambers.

They count 226,312,825 ordered lists. Many may never extend to a mesh. Allowing them is safe for an upper bound. The greatest weight is 1,175, the total weight of the hull is 1,200 and all four maximizing lists do extend. Only the independent program further splits at supporting planes as a diagnostic. Those additional chambers play no role in the search.

## Geometric and formal checks

[example.py](example.py) verifies the matching old and new meshes, all four regular lifts on each side of the flip, the single backward contact and the shelling attachments. With the two optional logs it checks that the attaining lists match the paper exactly. [limit.py](limit.py) checks every determinant and projected sign as a polynomial on the entire indicated interval. It verifies the nonconforming edges and the three endpoint requirements at the limit.

[ViewShelling.lean](ViewShelling.lean) verifies seven finite statements for the 22-cell repaired order in the first row. These cover the sites, volume sum, boundary and internal face counts, strict sidedness, the crossing from cell 18 to 19 at face 469, the attaching triangles in the given order and 231 separating forms for pairs of cells. These checks reduce in the kernel. The only printed axiom dependency is propositional extensionality. The geometry interpreting these tests, the exclusion for arbitrary views, regularity and the deformation proof remain outside Lean.

Nazeeh Abdul-Hadi selected and directed the investigation and set its requirements. OpenAI Codex developed the arguments, software, figures, formal checks and drafts. The reviews are internal to the project.
