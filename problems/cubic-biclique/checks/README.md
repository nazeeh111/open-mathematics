# Reproduction and checks

Run from the parent directory of this file, using Python 3.11 or later with assertions enabled. All arithmetic checks use the standard library. The mathematical proof does not depend on them.

```sh
python3 -B checks/irregular.py
python3 -B checks/wheel.py
python3 -B checks/regular.py
python3 -B checks/regular.py --graph k1 --model irregular-H --values
```

## Exact obstruction

[Code](irregular.py) · [Output](irregular.txt)

The first calculation uses the integer matrix $M=2^{17}H_{1/2}$ and enumerates all spin assignments for the irregular graph and every comparison biclique. It checks all edges and the degree sequence. Symmetric rational elimination permits both one-dimensional pivots and two-dimensional zero-diagonal pivots. It gives inertia $(1,2,3)$ in positive, negative, zero order.

The second calculation builds the unscaled rational interaction from the signed vectors, uses the covariance formula for the graph and sums out one part of each biclique. It checks every scaling power against the first calculation. With $z=Z(G_*,M)$ and $b_{rs}=Z(K_{r,s},M)$ it obtains

$$
P=b_{23}^4 b_{34}^2 b_{24}^3 b_{13}^8 b_{14}^{12},
\qquad \left\lfloor 2^{135}\left(\frac{z^{24}}P-1\right)\right\rfloor=2008.
$$

The scaled ratio is unchanged because $6\cdot24=144$ is the total number of edge factors on either side. Thus the strict reversal for the irregular graph is an integer comparison. A separate review recomputed the graph by eliminating leaves and enumerated each biclique independently.

## Local bounds

[Code](wheel.py) · [Output](wheel.txt)

Sixteen rational tests evaluate the wheel, $K_4$, $K_{3,3}$ and the fourth moment directly. They include nonuniform and zero masses. The radical in Proposition 3.1 is checked by squaring the positive part of the excess over $1+s$. Every test satisfies the wheel comparison, with strictness when $s>0$.

## Cubic comparisons

[Code](regular.py) · [Output](regular.txt)

Twelve simple cubic graphs, including the empty graph, were tested against seven interactions. Each graph and its bipartite double cover were checked for loops, repeated edges and degrees. For a simple cubic graph, the cover replaces each edge $uv$ with $u_0v_1$ and $v_0u_1$. Each lift has three distinct neighbours in the other class. The matrix is unchanged and the vertex count doubles.

The checks compare the exact integers $Z(G,H)^6$ and $Z(K_{3,3},H)^n$, then compare $Z(G,H)^2$ to the cover partition function. Variable elimination keeps the integers in the tables exact. Direct enumeration checks all inputs with at most six vertices and selected larger cases. The benchmark is also checked by summing over one side. The two inertia calculations use symmetric elimination and the characteristic polynomial from Newton identities. Descartes' two sign-variation bounds sum to the full nonzero degree for these real-rooted polynomials.

| Comparison | Strict | Equal | Reversed |
| --- | ---: | ---: | ---: |
| Cubic benchmark | 60 | 24 | 0 |
| Double cover | 54 | 30 | 0 |

The `k0`, `k1` and `k2` graphs exercise all three matching sizes in Figure 1. The double-cover test is diagnostic. No step of the proof requires that stronger comparison. The separate negative control uses a matrix with two positive eigenvalues and reverses the cubic bound on $K_4$. Each row can be run separately by name using `--graph` and `--model`.

## Paper build

[Source](../paper/main.tex) · [Bundle](../arxiv.tar.gz) · [PDF](../paper.pdf) · [Build check](build_paper.py)

```sh
python3 -B checks/build_paper.py --work-dir paper-build --render rendered-pages
```

Use fresh directory names, pdfLaTeX and Poppler. Omit `--render` to skip rendering. The script checks the archive against the authored source and runs three passes with shell escape disabled in each of two clean directories. It rejects TeX warnings, overflow and unresolved references. Use `--write` only when regenerating the bundle and PDF.

The two TeX Live 2026 builds produced identical eight-page PDFs. All eight rendered pages were inspected, including the three cases in Figure 1. The source archive contains only `main.tex`. Different TeX distributions may produce different binary files.

| Artifact | SHA-256 |
| --- | --- |
| LaTeX | `0a9c5f2d6a0de923babac4b9fd3a1d3de82431409765b289b716c8b12f55508a` |
| Source archive | `34c05ad2a2ad3a0ee8363eea279f1e7e99fc37afd997dd4e05d20a09a2f82d2e` |
| PDF | `66997cfdb589e5364e4286f22cb0f476b6203af08974cbff79728cd636bfd595` |
