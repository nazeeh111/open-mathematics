# Local rigidity of the 28-cut Bell phase choice

Take the [specified quadratic phases](bell_search.md) on the 1,296 Bell-code words. In a neighborhood of this phase vector, every other vector up to global phase has **at most 22 perfect balanced cuts**. This statement concerns the entire torus of complex phases on the fixed support.

To see this, write a perturbation as $\lambda_0(g)e^{if(g)}$, with $f:G\to\mathbb R$. For each of the 28 originally perfect cuts with split pairs, let $H$ be the group of allowed variations in the old word at fixed intact row label, and $D$ the group of displacements leaving the absent pair fixed. Both are the full group in an all-split cut. Write $H=H_2\times H_3$ and $D=D_2\times D_3$. For each prime the reference row-overlap phase with displacement $d$ has a linear exponent on the old word; restricted to the fibre directions this is a bilinear form $B_p(h,d)$. Its two terms are the polar form of the reference phase and the split Weyl phase from [the cut equations](bell_constraints.md). Each map $D_p\to H_p^*$ is invertible on these perfect cuts.

Linearizing an overlap at displacement $d\ne0$ gives the fibre sum of the reference character times $i(f(g+d)-f(g))$. Take the Fourier expansion of $f$ on $G$. A frequency $k=(k_2,k_3)$ can contribute only when $B_p(\cdot,d_p)=-k_p|_{H_p}$ for both primes, which uniquely determines $d$. At fixed $d$, the contributing frequencies restrict identically on $H$. Their ratios are distinct characters on $G/H$. Varying the fibre over all intact labels separates them by Fourier inversion; the reference character contributes only a common nonzero factor on a fibre. The coefficient of a contributing mode must therefore vanish unless $\chi_k(d)=1$. For $d=0$ the difference vanishes automatically. Coprimality makes the surviving condition equivalent to $k_p\cdot d_p=0\pmod p$ for each prime separately. The three two-intact-pair cuts are insensitive to all phases.

The [finite-field verifier](bell_tangent.py) counts, for each nonconstant prime-sector frequency, how many of the 28 cuts disallow it at first order.

| Sector | Disallowed cuts : number of frequencies |
|---|---|
| Binary | 12 : 12, 16 : 3 |
| Ternary | 6 : 8, 12 : 8, 13 : 16, 16 : 16, 18 : 24, 20 : 8 |

A mixed frequency loses at least the larger of its two sector losses. Hence any 23 of the 28 cuts leave only the constant frequency in the real tangent kernel. Fixing global phase removes it. The real Jacobian is then injective, so a square full-rank selection of real overlap components gives local isolation by the inverse function theorem. There are finitely many selections of 23 cuts, and the seven originally failing cuts continue to fail sufficiently nearby by continuity. This proves the neighborhood claim. It leaves distant phase solutions open.

## Curvature of the full error

Local rigidity for keeping exact cuts does not preclude a descent in the sum of marginal purities. For each cut use normalized purity $1296\operatorname{Tr}(\rho_S^2)$, equal to one at perfection. Weyl orthogonality gives this as the sum over displacements of the mean over cosets of the squared absolute normalized fibre overlaps (the zero displacement contributes one). The quadratic Taylor coefficient of the sum for $f$ is diagonal in its Fourier modes. For mode $k$, with unitary characters and coefficients in the normalized counting measure, the contribution from a split cut is
$$
\sum_{d\in D}|\chi_k(d)-1|^2
\left({\bf1}_{B(\cdot,d)=-k|_H}-{\bf1}_{B(\cdot,d)=0}\right).
$$
Here $B$ denotes the combined character in both prime sectors. The positive term is the norm square of the linearized overlap; averaging the fibre cosets separates Fourier modes. The negative term comes from twice the real part of the reference overlap times the quadratic term $-(f(g+d)-f(g))^2/2$, which contributes only on the kernel of $B$. The first derivative of the squared norm is zero there because the phase perturbation is real. Two-intact cuts remain constant.

The [curvature calculation](bell_curvature.py) finds 1,292 negative modes, three positive modes and the constant zero mode, counted over all 1,296 Fourier characters. The sign counts also give the real multiplicities because conjugate frequencies have the same coefficient. The smallest coefficient is $-202$. Thus this reference is a saddle for minimizing the total purity even though its exact cut count is locally isolated.
