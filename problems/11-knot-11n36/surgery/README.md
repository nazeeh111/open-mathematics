# Integral surgery test for a single band to the unknot

A single nonorientable band to the unknot would give an integral surgery presentation of the double branched cover by the Montesinos trick. In the KnotInfo orientation, where the classical signature is −2, the required surgery coefficient is +67 by the [linking form and signature calculation](../cover/README.md). The L-space condition, Casson–Walker and absolute Reidemeister torsion force a unique candidate Alexander polynomial. Any surgery knot realizing the cover must be a genus-24 hyperbolic L-space knot. The existence of such a surgery remains open.

The surgery source in this particular construction also carries a strong
inversion. In the double cover of the unknot, the inverse band is supported
in a rational tangle ball. Its lift is a solid torus whose core is the
surgery knot. The covering involution on that torus reverses the core
and has two fixed points on it.

## L-space and Casson–Walker computations

The same SnapPy planar diagram is used for the Jones polynomial and for the signature convention in the filling calculation. The reduced Khovanov cube over F2 gives rank 67. The Ozsváth–Szabó spectral sequence and the lower bound from the Euler characteristic force the branched cover to be an L-space over F2. Khovanov controls give ranks 3 and 5 for the trefoil and figure-eight knot. [Ozsváth–Szabó, On the Heegaard Floer homology of branched double-covers](https://arxiv.org/abs/math/0309170)

The Kauffman bracket uses `t=A^(-4)`. Its derivative ratio at −1 is `−120/67` for the signature-−2 diagram. The positive trefoil control gives `t+t^3−t^4` and ratio `−8/3`. Its signature is −2 and Mullins's formula yields `λ(L(3,1))=−1/36`. This calibrates the sign when working from diagram data. In the normalization extending Casson's invariant, the formula is `λ(Σ(K))=σ(K)/8−V'_K(−1)/(12V_K(−1))`. Thus `λ(Y)=−27/268` and `λ(L(67,1))=−715/268`. The surgery formula gives `Δ''(1)=2·67·(λ(Y)−λ(L(67,1)))=344`. [Lee, discussion of Mullins's formula](https://arxiv.org/html/2610.25430v1) · [Casson–Walker surgery normalization](https://www.ma.ic.ac.uk/~ssivek/papers/smalldeterminant.pdf)

## Absolute torsion

The orbifold meridional filling of slope `(2,0)` on the knot exterior lifts to honest filling in its cyclic double cover. Regina recognizes the pinned triangulation `lLLALAMPcbddcfggijjkkdwjjctuaisqs` as a graph of three Seifert-fibered pieces. Trefoil exteriors with invariants `D(2,1)(3,1)` and `D(2,1)(3,2)` flank the central `A(2,1)` cable space. In Regina's fiber-then-boundary basis the gluing relations between the central fibers and the end fibers are `f0=o, o0=f` and `f1=o', o1=f+o'`.

Normalize the cyclic character by `f=10` modulo 67. The Seifert relations give `o0=5f0/6` and `o1=7f1/6`, hence `f0=12`, `f1=60`. These satisfy the central relation `o+o'=f/2` modulo 67. The exceptional core characters are `5,6,4,30,20`, obtained by dividing the corresponding regular fiber class by the multiplicity. Remove exceptional solid tori from each piece to obtain a circle product over a punctured surface of Euler characteristic −1. Its torsion contributes one regular fiber difference. Reattaching the exceptional solid tori divides by the corresponding core differences. Each JSJ torus has torsion 1. Consequently the product formula gives

$$
\tau_Y(z)\doteq
\frac{(z^{10}-1)(z^{12}-1)(z^{60}-1)}
{(z^5-1)(z^6-1)(z^4-1)(z^{30}-1)(z^{20}-1)}
$$

at a primitive 67th root, where equality permits a factor of `±z^k`. [Friedl, L²-invariants and 3-manifolds I](https://perso.math.univ-toulouse.fr/jraimbau/2016/10/09/l2-invariants-and-3-manifolds-i-stefan-friedl/) · [Nicolaescu, The Reidemeister Torsion of 3-Manifolds, Theorem 2.41](https://www.nzdr.ru/data/media/biblio/kolxoz/M/MD/MDat/Nicolaescu%20L.I.%20The%20Reidemeister%20torsion%20of%203-manifolds%20%28de%20Gruyter%2C%202003%29%28ISBN%203110173832%29%28264s%29_MDat_.pdf)

For integral surgery on a knot $C$, the surgery formula gives $\tau_Y(z)\doteq\Delta_C(z^u)/((1-z^u)(1-z^{-u}))$ for some unit $u$ modulo 67. The [inverse spectrum check](../torsion_candidates/fold.py) tests all admissible Laurent polynomials, accounting for the overlap between exponents $33$ and $-34$ modulo 67. The degree bound $g\le34$ comes from the L-space surgery bound $67\ge2g-1$. The two surviving degrees are 24 and 34, with $\Delta''(1)=344$ and $478$ respectively. Casson–Walker therefore selects degree 24. [Ozsváth–Szabó, On knot Floer homology and lens space surgeries](https://arxiv.org/abs/math/0303017)

The degree-24 polynomial in `torsion.py` matches with $u=12$ in the graph character. The identity is exact after cross-multiplication in $\mathbf Z[z]/(z^{67}-1)$. The twisted simplicial chain computation independently matches all 66 nontrivial characters in each of the fields $\mathbf F_{269}$ and $\mathbf F_{1609}$ and matches the lens-space control in $\mathbf F_{269}$. The candidate has alternating unit coefficients, a top gap of one and torsion coefficient $t_0=8$.

## The surgery knot would have to be hyperbolic

The degree-48 integral polynomial $f=t^{24}\Delta_C$ is irreducible modulo 7, hence over $\mathbf Z$. The replay verifies $x^{7^{48}}\equiv x\pmod{f}$ and the coprimality of $f$ with both $x^{7^{24}}-x$ and $x^{7^{16}}-x$. These are the finite-field irreducibility checks for degree 48.

A graph knot's Alexander polynomial is a product of cyclotomic polynomials by the cabling and connected-sum formulas. Here $\Delta_C(-1)=17$. A cyclotomic factor with nonzero value divisible by 17 at $-1$ has index $2\cdot17^k$, and only $k=1$ can occur in a degree-48 polynomial. The replay gives a nonzero remainder when dividing by $\Phi_{34}$. Thus the surgery knot could not be a graph knot, including a torus knot. [Eisenbud–Neumann, Three-dimensional Link Theory](https://books.google.com/books/about/Three_dimensional_Link_Theory_and_Invari.html?id=w2CYDwAAQBAJ)

The same irreducibility check excludes every satellite L-space surgery source. A nontrivial satellite L-space knot has winding $w\ge2$ and a nontrivial L-space companion $J$. That companion is fibered, so $\Delta_J$ is nonconstant. The satellite Alexander formula $\Delta_C(t)=\Delta_P(t)\Delta_J(t^w)$ would then force the pattern factor to be a unit, since $f$ is irreducible. But $\Delta_J(t^w)$ cannot contain nonzero coefficients at both $t^{24}$ and $t^{23}$. A composite surgery knot is also impossible. The surgery knot is fibered, its connected-sum factors would be fibered, and any nontrivial fibered factor contributes a nonconstant Alexander factor. Hyperbolic knot exteriors remain the only possibility. [Winding-number restriction, Corollary 3.4](https://arxiv.org/html/2307.06815v3) · [Hanselman–Rasmussen–Watson, satellite companions](https://arxiv.org/abs/1604.03466) · [Ni, Knot Floer homology detects fibred knots](https://arxiv.org/abs/math/0607156)

## Replay

Use SnapPy 3.3.2, Spherogram 2.4.1 and Regina 7.4.1.

```sh
python diagram.py
python torsion.py
python graph_torsion.py
python irreducible.py
# To reproduce the two polynomial candidates, see ../torsion_candidates/README.md.
```
