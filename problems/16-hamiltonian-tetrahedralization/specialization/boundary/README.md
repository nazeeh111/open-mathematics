# One flattening boundary tetrahedron can destroy every path in the surviving dual

Let $0\le t\le1$ and take the convex hull of the following seven points. Only $x$ moves.

| Vertex | Coordinates | Vertex | Coordinates |
|---|---|---|---|
| $a$ | $(−2,2,6)$ | $b$ | $(4,2,8)$ |
| $c$ | $(0,0,0)$ | $d$ | $(0,8,0)$ |
| $x$ | $(−6,2,−t)$ | $y$ | $(8,4,0)$ |
| $h$ | $(0,1,4)$ | | |

For every $0<t\le1$ these points are in general position. The following five tetrahedra form a triangulation, listed in Hamiltonian path order.

```text
abch   abcd   acdx   cdxy   bcdy
```

At $t=0$ the tetrahedron $cdxy$ flattens into the quadrilateral facet in the plane $z=0$. It is the only coplanar quadruple. Removing this cell leaves a conforming triangulation whose boundary triangulates the quadrilateral along $cd$. Its dual is the three-leaf star: each of $abch,acdx,bcdy$ is adjacent only to the central cell $abcd$. All three leaves would have to be endpoints in a spanning path. Thus *every* ordering of this surviving triangulation fails. Geometrically, the sliver had joined the ears $acdx$ and $bcdy$ across triangular faces. Their limiting intersection is only the edge $cd$.

The same limiting polytope has a different vertex triangulation whose cells occur in the following path order:

```text
acdx   acdy   abdy   abcy   abch
```

This example rules out carrying a chosen Hamiltonian triangulation to the limit by simply dropping its zero-volume cells, even with just one flat quadruple on a supporting plane. It does not exclude choosing a different triangulation near the limit or retriangulating at the limit.

## Exact verification

Run `python3 verify.py` in this directory without optimization flags. The following checks constitute a finite certificate.

1. Compute the 35 oriented four-point determinants at $t=0,1$. The signs at 1 agree with the nonzero signs at 0. The only zero at 0 is $cdxy$, and its absolute determinant equals $64t$. Each determinant is affine in $t$ since only one vertex moves. Thus no quadruple changes sign on $(0,1]$.
2. At zero the facets are $abd,abh,ach,acx,adx,bch,bcy,bdy,cdxy$. For positive $t$ the last facet is replaced by $cxy,dxy$. These lists follow by testing the plane of each triple against the remaining points. At both endpoints the rational compatibility check verifies that all input points are extreme and that each pair of the advertised cells meets in exactly its common face. [Exact compatibility test and proof](../../obstruction/README.md)
3. In the order $abcd,acdx,bcdy,abch,cdxy$, the absolute determinants (six times tetrahedron volume) are $320,288+16t,512,8,64t$. Their sum $1128+80t$ equals the hull's normalized volume. The alternative triangulation at zero gives volumes $288,384,256,192,8$, also summing to 1128. The hull volume is evaluated by coning the facets avoiding $c$ to $c$. The only polygonal facet at zero contains $c$. Together with face compatibility, full volume proves coverage: a proper closed subset of the convex hull cannot omit a point without also omitting positive volume.
4. The endpoint checks suffice throughout $(0,1]$. For a uniform seven-point configuration in dimension three the only minimal affine dependences have five elements. The signs of their coefficients are the alternating four-point determinant signs, so the face compatibility tests at 1 remain valid at every positive parameter. For the same reason the supporting triples and extremality are constant there. Coning the fixed supporting triples gives a sum of absolute affine determinants of fixed signs, affine on this interval and continuous up to zero (the added boundary triangles at zero lie in the plane through $c$). Thus equality of the hull and cell volumes at 0 and 1 proves equality everywhere. Consecutive triples of shared labels give face-adjacency for the two displayed path orders, and the program computes the full surviving dual at zero.
