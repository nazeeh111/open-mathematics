# Concordance and mutation checks for 11n36

Fix the Knot Atlas chirality with signature `+2`. The mirror reverses all signatures and the normal Euler number. This packet leaves the smooth nonorientable four-genus at `{1, 2}`.

## Normal Euler number and cable concordance

The determinant is 67, hence the Arf invariant is 1 by the determinant criterion `67 ≡ 3 mod 8`. If a Möbius band `F` bounds the knot, the intersection form of its double branched cover `W` has rank one. The Gilmer–Livingston Brown invariant relation reads `σ + 4 Arf ≡ sign(W) − β(F) (mod 8)`, with both `sign(W)` and `β(F)` in `{−1,+1}`. The left side is 6 modulo 8, forcing `sign(W) = −1`. Gordon–Litherland gives `σ = sign(W) + e(F)/2`, so `e(F) = 6`. This uses the convention `e(F) = −lk(K,K')`. [Knot Atlas](https://www.math.toronto.edu/~drorbn/private/KAtlas/Knots11/11n36.html) · [Lee, Proposition 2.7](https://arxiv.org/html/2611.04243v1) · [Allen, Definition 2.1 and Theorem 2.4](https://nyjm.albany.edu/j/2023/29-41v.pdf)

A knot bounding a Möbius band in the three-sphere is a `(2,q)` cable of its core. Its classical signature has absolute value `|q|−1`, because the companion contributes its Levine–Tristram signature at 1, which is zero. Its determinant is `|q|`, because the companion contributes its Alexander polynomial at 1. If this knot were concordant to 11n36, signature invariance would give `|q|=3`. Concordance would make their connected sum with one mirror slice, whose determinant `3·67=201` would have to be a square by Fox–Milnor. Thus even topological concordance to a knot bounding a Möbius band in the three-sphere is impossible. This leaves the original four-ball question open. [Clark, Proposition 2.2](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/HOA/IJMMS/Volume1_1/729058.pdf) · [Litherland, Signatures of iterated torus knots](https://www.maths.ed.ac.uk/~v1ranick/papers/litherland.pdf)

## Floer calculations

The replay computes the full list of hat knot Floer generator bigradings over the field of two elements. For the Knot Atlas chirality, all 67 generators satisfy `M−A=1` and `τ=−1`. Spherogram's default representative has `M−A=−1` and `τ=+1`. The knot is Floer-thin, and its thin staircase is that of the corresponding trefoil. Consequently `v=Υ(1)=1` in the signature-positive convention. The Ozsváth–Stipsicz–Szabó bound `|v−e/4| ≤ b₁(F)/2` becomes equality for the remaining pair `(e,b₁)=(6,1)`. [Knot Floer calculator](https://github.com/3-manifolds/knot_floer_homology) · [Petkova, Lemma 7](https://ems.press/journals/qt/articles/4218) · [Ozsváth–Stipsicz–Szabó](https://academic.oup.com/imrn/article/2017/17/5137/3061059)

The involutive unoriented calculation also reduces to the trefoil. The model has `(67−3)/4=16` square summands, an even number. Hendricks–Manolescu's model pairs the squares under the involution, leaving an invariant length-one staircase and paired squares that are acyclic after inverting `U`. In the `τ=−1` staircase, all three generators have `δ=1`, with `∂a=∂b=Uc` and `ι` exchanging `a,b` and fixing `c`. In the involutive mapping cone, `a+b` gives a free class that never enters the image of `Q` in degree 1. The class of `c` survives in degree 1 and `Uc=Q(a+b)` in homology. These realize `(v_lower,v,v_upper)=(1,1,2)`, since the cone has no chains in degrees above 1, and the definition of `v_upper` adds 1. The difference is exactly 1, so the Binns–Kang–Simone–Truöl Möbius-band bound is saturated. [Hendricks–Manolescu, Section 8.3](https://web.stanford.edu/~cm5/hfi.pdf) · [Binns–Kang–Simone–Truöl, Definition 4.13 and Theorem 1.15](https://msp.org/agt/2025/25-4/agt-v25-n4-p12-p.pdf)

## Mutant and the limits of a cover-only obstruction

Mironov et al. give 11n36 and 11n44 as Conway mutants. The replay checks the identical-chirality mutation explicitly in the Spherogram diagram by a planar half-turn of the tangle with crossing labels 0 through 4. It also replays Lee–Sabloff's published one-band surgery for 11n44 and checks the resulting six-crossing diagram against the mirror of Spherogram's Stevedore knot `6_1`, which is ribbon. Thus the common oriented double branched cover admits the rank-one definite filling required by the Möbius-band obstruction. A lower-bound argument based solely on the oriented branched cover and the existence of such a filling cannot separate these two mutants. The published band has attachments strictly on opposite sides of this mutation sphere. The straightforward operation of mutating in a ball disjoint from that band does not apply to the displayed diagrams. [Mironov et al., equation 68](https://scoap3-prod-backend.s3.cern.ch/media/files/21423/10.1016/j.nuclphysb.2017.08.016_a.pdf) · [Lee–Sabloff data, 11n44 row](https://github.com/LeeJoPing/Mobius-Band-Search/blob/main/knot_3-14data.csv#L661)

## Replay

```sh
python -m pip install spherogram==2.4.1 knot_floer_homology==1.2.2
python replay.py
```

## Transporting the Conway bands across mutation

Two diagrammatic bands from `11n36` give the Conway knot `11n34`. The first is the short band in the [locally flat certificate](../topological/README.md). The second comes from the forward search's [candidate triage](../bands/triage.jsonl). Their unreduced target diagrams have 14 and 20 crossings. For each, `marked_mutation.py` checks every connected partition of the crossings with two or more crossings on each side, four cut edges, and one boundary cycle through the four ports. Both diagrams have six such partitions. The replay tests all three half-turns of each tangle using meridian-preserving SnapPy isometries.

The only two half-turns giving Kinoshita–Terasaka `11n42` for either band rotate the tangle on crossings 0 through 4. The replay matches its ports and internal adjacencies before and after the band. Each of these half-turns on the corresponding `11n36` source diagram gives `11n44`. The same operation therefore leads back to the mutant which already bounds a smooth Möbius band. The finite check covers the displayed banded diagrams and leaves open other marked diagram presentations and other bands.

Run `python marked_mutation.py` with SnapPy 3.3.2 and Spherogram 2.4.1. The knot identifications use meridian-preserving isometries of hyperbolic exteriors.

## A restriction on obtaining a band by concordance

The polynomial
$$
P(t)=t^8-4t^7+8t^6-13t^5+15t^4-13t^3+8t^2-4t+1
$$
of 11n36 is irreducible over the integers. Modulo 2 it is
$t^8+t^5+t^4+t^3+1$. Division by each monic polynomial of degree 1
through 4 gives nonzero remainder, which proves irreducibility in degree 8.
The polynomial is monic, so irreducibility lifts by Gauss's lemma. The
[checker](ribbon_minimal.py) reconstructs it from the atlas diagram,
performs all 30 binary polynomial divisions, and checks the genus and
fiberedness using knot Floer homology.

For any knot $J$ topologically or smoothly concordant to 11n36, the
product $P(t)\Delta_J(t)$ is a Fox–Milnor norm up to a Laurent unit.
The reciprocal irreducible factor $P$ has even multiplicity in a norm.
Hence it divides $\Delta_J$ and the Seifert genus of $J$ is at least
four. The source itself has genus four, so its concordance genus is four.

In particular, let a smooth ribbon concordance run from $J$ (the bottom)
to 11n36 (the top), with only births and saddles. Alexander divisibility
in a ribbon concordance gives $\Delta_J\mid P$, so $\Delta_J=P$ up to units.
Fiberedness descends from the top knot to the bottom knot. Both are now
fibered of genus four. Gordon's equal-genus result implies they are
isotopic. Thus a ribbon concordance with 11n36 at its top cannot produce
a distinct lower knot already known to bound a Möbius band. An arbitrary
smooth concordance to a genus-four or higher knot remains possible.
[Fox and Milnor](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7307/ojm03_02_08.pdf) ·
[Ribbon concordance facts, introduction](https://msp.org/pjm/2025/335-1/pjm-v335-n1-p04-p.pdf) ·
[Zemke's application of Gordon's Lemma 3.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v190-n3-p05-s.pdf)
