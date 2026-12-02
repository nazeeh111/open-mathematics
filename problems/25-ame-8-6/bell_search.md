# Bell-label phase test

Here the first endpoint of each pair is the row index of its Bell matrix. The [frequency audit](bell_constraints.md) places the second endpoint on the row side; swapping the two ends of every pair converts between the conventions and permutes the list of cuts.

For each local prime $p\in\{2,3\}$, label a Bell state by $(x,z)\in\mathbb F_p^2$ using the matrix $W_{x,z}=X^x Z^z$. Identify $(x,z)$ with $x+\eta z$ in $\mathbb F_{p^2}$, using $\eta^2+\eta+1=0$ for $p=2$ and $\eta^2+1=0$ for $p=3$. The four Bell labels come from $(a,b,a+b,a+\eta b)$. The mixed-prime tensor uses a flat sum over the $2^4 3^4=1296$ pairs of codewords, with coefficient magnitude $1/36$ in the normalized Bell basis.

## Balanced cut equations

For cuts with two intact Bell pairs on each side, the MDS property makes the flattening a phased permutation in the Bell basis. For cuts with one intact pair on each side, fix the old intact-left label and take a nonzero codeword displacement $d$ vanishing on the intact-right coordinate. The row Gram condition sums over all old codewords $c$ matching that fixed label. For cuts splitting every pair, the condition sums over the full code for every nonzero $d$. These tests are necessary and sufficient because the remaining Weyl matrices for the displacement span mutually orthogonal directions, and the equal-displacement overlaps are diagonal with constant norm. In the one-intact-pair case, the intact-left displacement already distinguishes the entire displacement among those vanishing on the intact right.

Up to terms depending only on $d$, the Weyl phase on each split pair is $-d_zc_x$ when the first end is on the row side and $-d_xc_z$ when the second end is on the row side. This follows from multiplying $W_{c+d}W_c^\dagger$ or $W_{c+d}^{T}(W_c^{T})^\dagger$. The phase ratio contributes another factor $\lambda(c+d)\overline{\lambda(c)}$.

## Exact comparison

For quadratic phases on the binary and ternary code coordinates, the row-overlap exponents are linear in the old codeword on each fibre. A cut is perfect precisely when the bilinear map from the displacement space into the dual of the fibre direction space is invertible in each prime. The verifier exhausts the 1024 binary quadratic choices and finds the maximum of 28 perfect balanced cuts. A seeded ternary phase search finds a pair that attains 28 common perfect cuts. The matrices in the two constants of the verifier specify that pair by the upper-triangular entries of their symmetric polar forms. Binary diagonal entries correspond to phases $i^{c_i}$; ternary diagonal entries correspond to the usual quadratic coefficient divided by two modulo three.

## Arbitrary selectors multiplying a ternary linear phase

Consider phases $\lambda(c_2,c_3)=\lambda_2(c_2)\lambda_3(c_3)\omega^{k(c_2)\cdot c_3}$, with quadratic reference phases, $\omega=e^{2\pi i/3}$, and an arbitrary map $k:\mathbb F_2^4\to\mathbb F_3^4$. Every perfect cut for this family must already be perfect in both reference factors.

If the ternary polar map is singular, set $d_2=0$ and take a nonzero ternary kernel displacement $d_3$. For each binary old codeword, the ternary overlap sum is a cubic root of unity times the fibre size $3^r$, where $r=2$ or $4$ according to the cut. The normalized sum would need to vanish. Reducing it in the cyclotomic integers by $\omega\mapsto1$ in characteristic three gives $2^r\ne0$. Thus this cut stays imperfect.

If the ternary map is invertible but the binary map is singular, choose a nonzero binary kernel displacement and fix the old intact labels, if any. For each binary old codeword there is exactly one ternary displacement that makes its ternary overlap sum survive. This follows from invertibility of the ternary map, since the coupling adds a linear character determined by the old and new binary codewords. If all overlap equations held, divide each by $3^r$, remove its common displacement-only phase, sum over all ternary displacements and reduce $\omega\mapsto1$ in characteristic three. The common binary displacement-only phase can also be removed, since the binary displacement lies in the kernel. The result is again $2^r\ne0$ because each binary old codeword occurs exactly once. So the coupling cannot improve any cut that fails in the reference tensor.

In particular this family stays at or below the 28-cut qubit optimum, including arbitrary nonlinear choices of the selector map. [Zhang, Ning, Shi and Zhang, eight-qubit extremal result](https://arxiv.org/html/2411.12208v1).

## Coupling with a ternary quadratic phase

A separate finite check multiplies the explicit 28-cut phase pair by $\omega^{c_{2,i}c_{3,j}^2}$, with $i,j\in\{0,1,2,3\}$. This phase lies outside the selector theorem. The exact row-overlap test accumulates three signed integer coefficients, one per residue of the ternary exponent. Their sum against $(1,\omega,\omega^2)$ vanishes exactly when the coefficients are equal.

| Binary coordinate | Ternary coordinate 0 | 1 | 2 | 3 |
|---:|---:|---:|---:|---:|
| 0 | 14 | 14 | 10 | 10 |
| 1 | 14 | 14 | 10 | 10 |
| 2 | 12 | 12 | 14 | 14 |
| 3 | 12 | 12 | 14 | 14 |

The table gives the number of perfect unordered balanced cuts for each coupling. Run the verifier with the flag **--mixed** to reproduce it. The scope of this finite screen is the displayed reference pair and those sixteen couplings. [Verifier](bell_search.py).
