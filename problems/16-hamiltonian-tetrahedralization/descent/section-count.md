# A lower bound for every mesh across triangular sections

Let a simplicial convex 3-polytope be recursively cut into convex chambers along triangles whose three edges are polytope edges. Each triangle is the entire plane section, and the chambers form a tree. For any vertex-only tetrahedralization, let $s$ count the prescribed sections missing as triangular faces. Cut at the remaining sections. Let $q$ count the resulting regions containing at least one chamber whose boundary is a nonstacked triangulated 2-sphere. A stacked 2-sphere is obtained from the tetrahedral boundary by repeatedly subdividing a triangular facet with a new vertex.

**Every such tetrahedralization has at least $s+q$ interior edges and at least $n-3+s+q$ tetrahedra**, where $n$ is the number of polytope vertices. The count applies to arbitrary chamber sizes and all geometric tetrahedralizations. Only one unit of $q$ is claimed for a region that contains several nonstacked chambers.

## Proof

Consider one region bounded by retained sections and exterior faces. Its mesh is a triangulated ball with all $v$ vertices on the boundary. Suppose it contains $k$ chambers, with $v_j$ vertices on chamber $j$, and let $i$ be the number of interior mesh edges in the region. Every chamber edge is on the region boundary since it is a polytope edge. Rooting the chamber tree shows that $\sum_j v_j=v+3(k-1)$. Adding one chamber attaches it along precisely its interface triangle, introducing its remaining vertices on the far side of that section.

Make a second triangulation of this region by coning each chamber boundary to its own new interior point. The two abstract balls share precisely their common triangulated exterior. Indeed the only faces of the second ball on original labels are chamber boundary triangles and their subfaces. The chamber triangles internal to this region are precisely the sections that the first mesh omits. All the new points have private labels. Thus gluing the two abstract complexes along their boundary forms a simplicial triangulation of a 3-sphere. Its numbers of vertices and edges are
\[
 f_0=v+k,\qquad f_1=3v-6+i+\sum_j v_j.
\]
Consequently $g_2=f_1-4f_0+10=i-(k-1)$. The Lower Bound Theorem gives $g_2\ge0$ and its equality case says that a sphere attaining zero is stacked. Every vertex link in a stacked 3-sphere is a stacked 2-sphere. This follows along the stacking sequence, since each stacking either leaves the link alone, stacks a triangle in it, or creates a fresh tetrahedral link. The link at each new cone point is exactly its chamber boundary. Thus a nonstacked chamber in this region forces $i\ge k$. [Kalai, *Rigidity and the lower bound theorem I*](https://cris.huji.ac.il/en/publications/rigidity-and-the-lower-bound-theorem-1/)

Summing over regions counts each omitted section and each interior edge exactly once. The sides of a retained triangle are exterior polytope edges, so a mesh edge interior to the polytope cannot become an edge on the boundary of a cut piece. Euler's formula and triangle–tetrahedron incidence give $n-3+i(T)$ tetrahedra. The auxiliary cone points occur only in the comparison sphere.

## Sharp consequences for stackings on a bipyramid

Start with a $k$-gonal bipyramid, $k\ge4$, and perform $b$ triangular stackings in any arrangement. Write $D$ for the diameter in edges of the tree of the bipyramid and the $b$ tetrahedra. In every convex realization of this type the minimum size of a Hamiltonian **cycle** mesh is exactly $n-2+b$. Every Hamiltonian **path** mesh has at least $n-2+b-D$ cells.

The bipyramid boundary has minimum degree four, whereas any stacked 2-sphere has a degree-three vertex. Hence $q=1$. A retained section is a bridge in the mesh dual. A cycle must omit every section. In a spanning path each retained bridge separates its two endpoints, so all retained sections lie on their route in the original chamber tree. At most $D$ can survive. For a prescribed pair of boundary facets this can be tightened to the distance between their original chambers.

For the cycle upper bound use the $k$-cell fan around the pole diagonal, and restore every stacking in parent-before-child order. At each restoration flip the cap tetrahedron and the incident host cell into three tetrahedra. The three new cells form a dual triangle and can replace the host cell in its cyclic order while preserving both contacts. Each stacking increases the total cell count by two and the vertex count by one. Thus the final count is $k+2b=n-2+b$. The section and restoration argument works for every convex realization. [Bipyramid fan](bipyramids.md) · [Geometric restoration proof](tree.md)

The path bound is attained whenever a diametral route passes through the bipyramid and its two interface triangles there use consecutive rim edges. It also suffices for the bipyramid to be an endpoint of a diametral route. Open the fan cycle at the edge between the two designated cells, or at any cycle edge incident to the single designated cell. Append the tetrahedral route cells across their unaltered interfaces, and restore the other tetrahedra by the same flips. This retains precisely $D$ interfaces. When $b=0$, opening the fan directly attains the bound.

## An unrestricted endpoint test on eight vertices

The [eight-vertex integer fixture](../simple/fan_gap.py) consists of an octahedron on labels 2 through 7 capped at 347 and 234. The [exact census](../simple/fan_ports.py) enumerates all 132 tetrahedralizations. Of these, 128 have Hamiltonian paths. All 66 unordered pairs of distinct boundary facets can serve as endpoints. Their minimum sizes are six cells for nine pairs, seven for 30, eight for 25 and nine for two. The last two pairs are 235 with 467 and 246 with 357. Run `python3 ../simple/fan_ports.py` from this directory to obtain every pair, count and minimum path witness at the unrestricted minimum size.

The unrestricted minimum of six and the two minimizing paths up to reversal hold for every realization of this boundary type. Six cells give one interior edge, forcing both sections to be retained by the bound. Each octahedron tetrahedron contains an opposite pair, so a single interior edge forces a fan about one of 27, 36 and 45. In the 27 fan both cap leaves attach to cell 2347. In each other fan they attach to adjacent cells of a four-cycle, with exactly one spanning path between those two cells. Thus the fixed-filling obstruction on this fixture disappears even with arbitrary prescribed entrance and exit on the tested integer realization.

[SectionCount.lean](../lean/SectionCount.lean) verifies the chamber count, doubled-sphere arithmetic, sum over cut regions, parity for a walk crossing a cut, and the resulting conditional path and cycle counts. The construction of the comparison sphere, the Lower Bound Theorem and the geometric interpretation of the tree cuts are supplied by the written argument.

Nazeeh Abdul-Hadi selected the unrestricted existence problem and required exclusions to apply to every allowed mesh. OpenAI Codex developed the chamber comparison, derived the bounds and implemented the checks. The general existence question remains open. [Problem 29](https://topp.openproblem.net/p29)
