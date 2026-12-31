# Counting lattice sites in binary pallet loading

[Paper](mesh-bound.pdf) · [LaTeX](mesh-bound.tex) · [Source archive](mesh-bound-arxiv.tar.gz) · [Arithmetic test](mesh_bound.py) · [Independent checks](audit_mesh.py)

## Result

The finite test rules out some area targets using four counts from a signed auxiliary packing. It works for arbitrary real placements of the original tiles via the signed reduction cited in the paper. A failed necessary inequality proves that the target cannot fit. Passing it can leave the instance open.

The two short modular steps, divided by their respective tile lengths, approach a common fraction. Write this fraction as $d/(c+d)$ in lowest terms with $c>d\ge2$. If both period counts grow and the area target fits, the turn count satisfies

$$
 \limsup\frac{m}{pq}\le\frac{(c+d)^2}{2c^2+\min(c,2d-1)} .
$$

In particular the coefficient is $25/21$ at $2/5$ and $(2k+1)^2/(2(2k-1)^2+3)$ at $2/(2k+1)$, for $k\ge2$. The test does not establish membership of the unrestricted problem in NP.

## Physical example

A pallet of size 321,453,928,804,709 by 321,453,929,596,603 with tiles of size 791,897 by 791,902 has optimum **164,777,283,824,107,527**. The area floor needs 6,641,166 lattice sites and the auxiliary board can supply at most 6,589,489. Eight grids attain one less than the area floor.

Run the test with the five positive integers in the order pallet width, pallet height, tile width, tile height and target. The optional mesh parameters default to $c=3,d=2$.

```sh
python3 -B mesh_bound.py 321453928804709 321453929596603 791897 791902 164777283824107528
python3 -B mesh_bound.py 321453928804709 321453929596603 791897 791902 164777283824107527
python3 -B audit_mesh.py
```

The first command rules out the area floor. The second accepts the next lower target by the signed one-tile-short theorem. The program also accepts integers with a `0b` prefix. A return of `UNKNOWN` means that the implemented rules leave this target undecided. The test requires Python 3.10 or later and the standard library.

## Reading a certificate

```python
from mesh_bound import instance, grids, tile, rational, rational_grids, inspect

W, H, a, b, N = instance(512)
blocks = grids(512)
last_placement = tile(512, N-2)
W, H, a, b, N, j, h, ell = rational(5, 2, 2**16)
certificate = rational_grids(5, 2, 2**16)
assert inspect(W, H, a, b, 5, 2)["excluded"]
```

A block is a tuple of lower-left coordinates, tile width and height, and column and row counts. The indexed reader uses zero-based positions. The general family chooses the midpoint of Theorem 5.1's interval by default. The explicit two-fifths example instead uses $29/24$. The arithmetic obstruction never enumerates the lattice, the centers or the tiles. The audit enumerates small local contact sets and small physical fixtures only.

## Verification boundary

The signed reduction uses the proofs in the referenced companion papers. The lattice count and the mixed-box charges are proved in Sections 3 and 4. The physical construction is checked independently by sorting horizontal endpoints and testing the intervening vertical intervals. Replays exercise transposition, a common scale factor with unused edge remainders, random access at grid boundaries, 248 rational meshes, and period counts through $2^{8192}$. The finite tests support the proof and provide no Lean formalization.

The archive contains one source file with vector diagrams and an inline bibliography. Extract it into a clean directory and run pdfLaTeX three times with shell escape disabled.

```sh
mkdir mesh-build
tar -xzf mesh-bound-arxiv.tar.gz -C mesh-build
cd mesh-build
pdflatex -no-shell-escape -halt-on-error mesh-bound.tex
pdflatex -no-shell-escape -halt-on-error mesh-bound.tex
pdflatex -no-shell-escape -halt-on-error mesh-bound.tex
```
