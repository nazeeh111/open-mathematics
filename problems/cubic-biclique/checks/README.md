# Reproduction and checks

Run from the problem directory one level above `checks/`, using Python 3.11 or later with assertions enabled. All arithmetic checks use the standard library. The mathematical proof does not depend on them.

```sh
python3 -B checks/irregular.py
python3 -B checks/wheel.py
python3 -B checks/regular.py
python3 -B checks/stability.py
python3 -B checks/rate.py
python3 -B checks/regular.py --graph k1 --model irregular-H --values
```

## Formal proof

The [Lean source and replay instructions](../lean/README.md) cover Theorems 1.1 through 1.3, the variable-measure theorem and the six-spin obstruction. The [verification record](../lean/verification.txt) gives the toolchain, input digest and kernel checks. The Python experiments below are independent of Lean.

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

## Stability and equality

[Code](stability.py) · [Output](stability.txt)

The graph check enumerates every labelled cubic graph through eight vertices. It tests each eligible centre and each first choice at distance two. A pair of subdivided bicliques joined at the two new vertices exercises the replacement argument. A 40-vertex prism gives three steps. The checks exclude centres within five steps of each selected endpoint and verify that no earlier deletion affects a later radius-four ball. A disconnected example tests interactions between the component count and the local argument.

For the numerical comparison the program works with the original matrix. If $U_H(x,y)$ is the contribution with two same-side spins fixed in $K_{3,3}$, then $U_H(x,y)=c^9\mu_x\mu_y U(x,y)$ by (2.1). Consequently the normalized row sums give the law $b(x)\mu_x$ of (5.1), and each nonzero row divided by its sum gives $p_x(y)\mu_y$. The program calculates $U_H$ both by fixing three spins on one side and by expanding the Gram matrix.

The square and cube roots in $\rho$ are enclosed by binary search with rational endpoints on the grid of step $10^{-108}$. The output bounds $1-\rho$ between consecutive powers of two, except at rank one, where independence holds exactly. For the six-spin interaction the interval is $(2^{-178},2^{-177})$. For every one of the 105 graph and matrix pairs the program checks $Z(G,H)^6\le L^{6m}Z(K_{3,3},H)^{|V(G)|}$, where $L\le\rho$ is the certified lower endpoint and $m$ counts selected pairs. It also checks equality in the original bound. The factor for triangles is omitted in this diagnostic. To replay a single interaction, use `--model irregular-H`.

## Uniform rate

[Code](rate.py) · [Output](rate.txt)

The calculations use ten exactly normalized interactions, including rare spins, zero masses, vanishing triple sums, $K=16$, and $s=2^{-192}$. The spin law is proportional to the cubes of integer amplitudes, so all weighted cubic graph sums can also be evaluated by ordinary integer elimination after scaling the matrix. The checks expand the same-side kernel both before and after centring, verify the scalar transfer at every triple, and use 108-digit rational intervals for the Hellinger estimate. The small-$T$ input exercises the positive branch below $7/25$.

For all 120 graph and interaction pairs the test checks the stronger rational factor $(1-s/M)^{\tau(G)+m}$, where $M=150\cdot39^2$. The covering count and $24\cdot188M\le 2^{30}$ give the exponential estimate in Theorem 1.3. The cube test checks both Cauchy–Schwarz steps and the lower bound $K^{1/6}$ on its normalized partition function. To replay a single input, use a command such as `python3 -B checks/rate.py --model small-T`.

## Paper build

[Source](../paper/main.tex) · [Bundle](../arxiv.tar.gz) · [PDF](../paper.pdf) · [Build check](build_paper.py)

```sh
python3 -B checks/build_paper.py --work-dir paper-build --render rendered-pages
```

Use fresh directory names, pdfLaTeX and Poppler. Omit `--render` to skip rendering. The script checks the archive against the authored source and runs three passes with shell escape disabled in each of two clean directories. It rejects TeX warnings, overflow and unresolved references. Use `--write` only when regenerating the bundle and PDF.

The two TeX Live 2026 builds produced identical twelve-page PDFs. All twelve rendered pages were inspected, including the three cases in Figure 1. The source archive contains only `main.tex`. Different TeX distributions may produce different binary files.

| Artifact | SHA-256 |
| --- | --- |
| LaTeX | `f5196eec801d0a5675077a35263c4229e0770f383495837d370a1f71aeb39963` |
| Source archive | `d1a3d95afc36d6b37ab13008af1f1a7b30b54a101db6e7d061e5f0d1dee34fca` |
| PDF | `4f694900901ed4a6895ebfc28c1c476651f009b397e9b75d5b09b23f8298be17` |
