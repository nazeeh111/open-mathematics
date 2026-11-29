# A smooth rank-one filling of the double cover of 11n36

The double branched cover of 11n36 bounds a simply connected smooth 4-manifold with intersection form [67], in the KnotInfo orientation with signature −2. The filling comes from a ribbon Möbius band for the Conway mutant 11n44. It makes the rank-one correction-term test and any obstruction to the existence of this ordinary filling incapable of ruling out a Möbius band for 11n36. The Möbius-band question for 11n36 asks whether its own deck involution extends to a filling with the requisite quotient and fixed surface.

## Diagram certificate

Run `python check_mutant_filling.py` with SnapPy 3.3.2 and Spherogram 2.4.1. The checker includes both published SnapPy PD codes and checks their table names.

In both diagrams, cut the four arcs between crossings 0–4 and crossings 5–10, in the zero-based SnapPy crossing order. Each side is connected. The outside diagrams agree, and the inside diagrams agree under the crossing permutation `(5 7)(8 10)` and addition of 2 to the port at each inside crossing, modulo 4. The boundary permutation on the outside ports is `((0,3) (4,2))((2,2) (3,3))`. This is a Conway half-turn. Mironov, Morozov, Morozov, Ramadevi and Singh also list the pair as mutants in §8.2, equation (110). [Primary mutant table](https://arxiv.org/abs/1504.00371)

The boundary of the double cover of a 2-string tangle is the torus covering the sphere with four marked branch points. In the pillowcase model, the sphere is the quotient of the torus by $x\mapsto -x$. A Conway half-turn lifts to translation by a nonzero 2-torsion point. That translation is isotopic to the identity on the torus. Gluing the same two tangle covers with and without it therefore gives orientation-preservingly homeomorphic double covers.

Lee and Sabloff give the 11n44 band `Band([(3, 2), (7, 3)], [], -1)`. The checker attaches it and replays explicit Reidemeister moves to a six-crossing stevedore diagram. In the included order and port convention, the band `Band([(0, 2), (3, 1)], [], -1)` on that diagram gives a two-component link that simplifies to the crossing-free unlink. Two disjoint disks with the reverse second band give the ribbon disk, and the reverse first band gives the ribbon Möbius band. The first band joins an arc internal to the outside tangle to an arc internal to the inside tangle, so this presentation does not transfer by rotating a tangle disjoint from the band. [Published 11n44 row](https://raw.githubusercontent.com/LeeJoPing/Mobius-Band-Search/refs/heads/main/knot_3-14data.csv)

## The filling and correction-term labels

The cover of the two trivial disks in the ribbon presentation is $S^1\times B^3$. Each band adds a 2-handle by the branched-cover construction. The resulting $W$ has a handle decomposition with one 1-handle and two 2-handles. Thus its fundamental group is cyclic and its second homology is torsion-free. The boundary has first homology of order 67. The homology exact sequence and duality give

$$
67 = |H_1(W;\mathbb Z)|^2\,|\det Q_W|.
$$

It follows that $W$ is simply connected, $H_2(W;\mathbb Z)\cong\mathbb Z$, and $|\det Q_W|=67$.

In the KnotInfo orientation, the symmetric Seifert matrix $A=V+V^T$ for 11n36 has determinant −67 and signature −2. Its inverse has entry $(A^{-1})_{00}=-52/67$. Thus the oriented boundary linking form has value $52/67$ on the generator $e_0$. The residue 52 is a nonsquare modulo 67 and −52 is a square. Under the convention $\lambda_{\partial W}=-Q_W^{-1}$, the orientation of $\Sigma(11n36)$ therefore requires $Q_W=[67]$. This also agrees with the sign forced by $\sigma+4\operatorname{Arf}\equiv2\pmod 8$ for a Möbius cover, since the Conway polynomial gives Arf invariant 1. [KnotInfo matrix and signature](https://knotinfo.org) · [Lee, Propositions 2.6 and 2.7](https://arxiv.org/html/2611.04243v1)

For Lee's correction-term inequality, take $Z=-\Sigma(11n36)$, $\ell=67$, and $M=0$. The equation $-52x^2\equiv1\pmod{67}$ has just the two roots $x=\pm3$. Thus one may take $g=3e_0$, and the existence of $-W$ implies

$$
4d(Z,t_s+jg)\ge 1-\frac{(2j-67)^2}{67},\qquad 0\le j<67.
$$

This establishes the full set of necessary inequalities without computing individual correction terms.
