# Visibility, local repairs and Hamiltonian paths

[Preprint](../visibility.pdf) · [LaTeX](../visibility.tex) · [Standalone arXiv archive](../visibility-arxiv.tar.gz)

A step is forward if the departing cell and the viewpoint are on the same open side of the shared triangle’s plane. The test for a parallel view uses an inward normal of the departing cell. Only the steps of the path are tested. A tie counts in neither direction.

Take eight cube corners with coordinates ±2 and the six points at distance $s$ on the coordinate axes. We use $s=5$ for $X$ and $s=3$ for $Y$.

| Choice of initial walk | $X$ | $Y$ |
|---|---:|---:|
| Largest forward fraction of the volume | 47/48 | 47/48 |
| Largest forward fraction admitting a local repair | 47/48 | 35/36 |
| Least number of backward steps in a complete walk without ties | 1 | 1 |

A local repair assigns each missed cell to one visited neighbor. Refill each such region on the original vertices, keeping its entire boundary and the old contacts between visits. A matching decides whether all the substitutions can be made together. Two successive flips at a single visit can be necessary. [The six-site example](sequential.py) exhibits this order dependence.

In $Y$ some optimal forward walks allow direct insertion **between** two consecutive visits. That changes the shared contact. Other optimal walks have widely separated contacts. At the viewpoint $(11,3,1)$ there is exactly one optimal order, the second row of [maxima.txt](maxima.txt). Its unique completed mesh needs six backward steps from that view and at least four even with a free choice of view.

The paper also determines the two minimum volumes missed throughout the projective class of $Y$. The ratio of the locally repairable shortfall to the unrestricted forward shortfall can approach $7/3$. Both solids satisfy [TOPP 29](https://topp.openproblem.net/p29). The general existence problem remains open.

## Reproduce the checks

Use Python 3.10 or newer, C++17 with Clang or GCC and Lean 4.19.0 with its standard library. Keep assertions enabled. The Python programs need no external packages. Run in this directory.

### Short tests

```sh
python3 -B sequential.py
python3 -B example.py
python3 -B limit.py
python3 -B repairs.py
lean -j1 -t0 -s 40000 -DwarningAsError=true ViewShelling.lean
lean -j1 -t0 -s 40000 -DwarningAsError=true InnerAxes.lean
```

### Full searches

```sh
set -eu
scratch=$(mktemp -d)
for s in 3 5
do
  for program in paths independent
  do
    out="$scratch/$program-$s"
    c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Werror \
      -DAXIAL_LENGTH="$s" "$program.cpp" -o "$out"
    "$out" > "$out.log"
    grep -E '^(Order|[0-9]+ )' "$out.log" | LC_ALL=C sort > "$out.rows"
  done
  cmp "$scratch/paths-$s.rows" "$scratch/independent-$s.rows"
done
python3 -B repairs.py "$scratch/paths-3.log" "$scratch/independent-3.log"
python3 -B example.py "$scratch/paths-5.log" "$scratch/independent-5.log"
```

Omitting the compile-time option keeps $s=5$. Each search prints 25 length rows giving length, number of ordered lists and greatest weight, plus the equality orders. Weight means six times volume. A number in an order is a site mask. For example, 533 is the sum of powers of two with exponents 0, 2, 4 and 9, hence the cell 0249. The letters A through D are sites 10 through 13.

| Axial distance | Chambers | Ordered lists | Maximum / hull weight | Equality lists in the sector |
|---|---:|---:|---:|---:|
| 3 | 3,289 | 265,575,242 | 564 / 576 | 16 |
| 5 | 3,530 | 226,312,825 | 1,175 / 1,200 | 4 |

[paths.cpp](paths.cpp) tests pairs by separating planes and constructs candidate rays by triple intersections. [independent.cpp](independent.cpp) tests pairs by signed affine dependences and clips viewpoint cones one plane at a time. Its extra split at supporting planes is diagnostic only. Signed coordinate permutations, perturbations off unused planes and a distant view realizing strict parallel signs justify the sector in the paper.

The two searches allow any ordered list of distinct pairwise compatible positive cells with a common forward viewpoint and whole triangular contacts. These include candidates that might not extend to a mesh. This gives a valid upper bound. Both short positive checks prove attainability and compare the exact equality lists with both logs.

## Verification scope

* [example.py](example.py) verifies the four regular completions for $X$, their new regular meshes, the single backward contact and the shelling attachments. [limit.py](limit.py) checks the deformation by polynomial signs over the whole indicated interval and verifies what fails at zero.
* [repairs.py](repairs.py) verifies the small weights, strict flip pairs, sixteen completions on $Y$ and the weight-560 repair. It counts directed Hamiltonian orders and enumerates sign patterns on the internal faces of the two fixed meshes with nonconsecutive contacts, without a symmetry restriction. [maxima.txt](maxima.txt) gives one homogeneous view, the missed tetrahedron and the path in each row.
* [ViewShelling.lean](ViewShelling.lean) checks seven finite statements for one 22-cell order on $X$, including 231 separating forms. The only reported dependency is propositional extensionality.
* [InnerAxes.lean](InnerAxes.lean) checks five finite statements with no axiom dependencies. These include the small weights among the 1,001 four-sets, the barycentric sign obstruction for every cell of weight below 16, and the weights and steps of the weight-560 and repaired orders. These statements use kernel reduction.

The Euclidean interpretation, the global searches, the general matching theorem, the projective bounds, regularity and the deformation argument are outside the Lean proofs. The release contains no formal proof of TOPP 29.

Nazeeh Abdul-Hadi selected and directed the investigation and set its requirements. OpenAI Codex developed the arguments, software, figures, formal checks and drafts. The reviews are internal to the project.
