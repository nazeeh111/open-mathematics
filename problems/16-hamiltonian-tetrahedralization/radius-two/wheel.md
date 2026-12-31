# Exact examples for a wheel at a flat attachment

Run [wheel.py](wheel.py) with Python 3.10 or later and assertions enabled. The file is self-contained and uses only the standard library.

```sh
python3 -B wheel.py
python3 -B wheel.py --orders
```

The first command verifies 32 paths on eight ten-vertex hulls. The second also prints the orders. A string such as `gpca` names the convex hull of the four vertices. The letters may appear in any order. The three-letter strings at the ends of each printed order give its entry and exit faces. The word `cycle` refers to a cycle used in the construction. Every printed result is a path through the entire hull.

## Coordinates and geometry

A row $(X,Y,Z,D)$ represents $(X/D,Y/D,Z/D)$, with $D>0$. The first three points $p,a,c$ are the coordinate unit vectors and $t=-c$. Keep

$$
g=(1,1,1,2),\qquad r=(9,30,10,39),\qquad y=(30,9,10,39)
$$

in homogeneous coordinates. Choose $m=11$ or $15$, then choose either row of the following table.

| Choice | $q$ | $v$ |
| --- | --- | --- |
| Direct | $(-1,0,0,1)$ | $(m,-2,0,20)$ |
| Mirror | $(-2,m,0,20)$ | $(0,-1,0,1)$ |

The last choice is $b=(18,27,5,40)$ for a strict crossing of $cb$ through $gpa$, or $b=(2,7,1,8)$ for an intersection on the open edge $ga$.

In the true edge graph all degrees are at least four and every vertex is within two steps of $p$. The rim at $p$ runs through $c,y,b,a,t,v$. Its only true interior chord is $ac$. The child $Q$ is the octahedron on $p,a,c,t,q,v$. The triangle $pac$ is a full section. In $Q$ the segment $pa$ is a true edge, but in the whole hull it is a diagonal of the unique quadrilateral facet $pbat$.

On the other side of the section the four cells

$$
gpca,\quad gpab,\quad grac,\quad grab
$$

form a wheel about $ga$. Two more cells $ygpc,ygpb$ complete that side. Performing the direct wheel change would put $b$ at the tip of the owner of $pac$. The point $b$ lies in the plane of $pat$, so this tip would fail the strict stacking test on $Q$. The script verifies the direct change before testing a repair that leaves both lower cells $grac,grab$ in place.

## What changes in the repair

Start with $W=Q\cup gpca$. The point $g$ is strictly beyond $pac$ and strictly beneath all other facets of $Q$. Add $gpab$ across $gpa$. Write $gpaz$ for the owner of this last face in the chosen mesh of $W$.

* With $z=t$, the triangle $pat$ is exposed. The edge $bt$ crosses $pa$. A switch on the quadrilateral replaces its two exterior triangles.
* With $z=v$ or $z=q$, the route uses the internal triangle $paz$. The edge $bz$ pierces the open triangle $gpa$, so three new cells replace $gpaz,gpab$. The exterior triangulation stays fixed.

The shifted owner comes from a two-to-three move at $m=15$ or a simultaneous diagonal change in two pyramids at $m=11$. Both cases occur with each position of $b$. Every route is checked on the original coordinates.

In the first orientation, a path in $W$ from $gpc$ to $gca$ retains its contacts. In the second orientation, opening a cycle of $W$ at the owner of $gpa$ yields a path from $gpb$ to $gab$ after the substitution. When the owner has shifted, the two cycle faces there have labels $pa$ and either $gp$ or $ga$. Both possibilities occur. The two lower cells follow in opposite orders in the two constructions.

For example, choose $m=11$, the direct row and the aligned position of $b$. Start from a cycle in $W$ with the owner shifted to $gpav$. The whole path from $ycg$ to $grc$ is

```text
cgpy bgpy bgpv cgpv cgqv acgq agqv aqtv aptv abpv abgv abgr acgr
```

## Checks and limitations

Integer determinants identify the supporting planes, all extreme sites and the true edges before triangulation. The program compares the total cell volume to a separate fan calculation on the boundary. It checks all triangle multiplicities, all ordered adjacencies and the marked faces.

To certify intersections, the program enumerates the minimal affine dependences of four or five vertices. No three are collinear. For each dependence the positive and negative coefficients specify two disjoint sets whose convex hulls intersect. Both sets cannot occur as faces of the mesh. Conversely, at an improper intersection cancel equal barycentric weights on common vertices. The remaining two disjoint sets support a dependence. Reducing it to a minimal dependence of the same signs gives one of the tested pairs. This detects improper intersections also at flat faces.

The checks include the intermediate pieces and repeat intermediate meshes when verifying different routes. They total 192 mesh checks, 19,484 tests of signed dependences and 416 cell visits in the 32 final paths. The examples verify these instances of the construction. The proof for arbitrary hulls of radius at most two is separate.
