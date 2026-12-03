# Extending a Hamiltonian mesh across a boundary edge

There is a convex nine-vertex example with the following properties. A pendant three-cell ring can be reduced by deleting a private rim vertex. The smaller hull has a Hamiltonian vertex mesh whose **only** extension preserving all its tetrahedra has no Hamiltonian path. A different mesh of the nine-vertex hull has a Hamiltonian path.

## Coordinates and the forced extension

Take poles $p=(0,0,1)$ and $q=(0,0,-1)$. The planar convex pentagon at height zero has corners $x=(1,-1)$, $u=(2,-1)$, $v=(2,1)$, $y=(1,1)$ and $z=(-1,0)$ in cyclic order. Add $L=(300,-201,101)/300$ and $R=(300,201,-101)/300$. These stack tetrahedra on $pxu$ and $qvy$, respectively, in both the polytope with $z$ and the one without it. This follows either from the strict supporting plane inequalities or from the integer determinant check below.

With $z$ omitted the following tetrahedra form a mesh in path order:

$$
Lpxu,\quad A_1=pqxu,\quad A_2=pquv,\quad A_3=pqvy,\quad Rqvy.
$$

The additional region upon restoring $z$ is the union of $B_x=pqxz$ and $B_y=pqyz$. Its boundary vertices are precisely $p,q,x,y,z$. The open segment $xy$ passes through the interior of the smaller hull. Thus a tetrahedron added to a mesh preserving the five old cells cannot contain both $x$ and $y$. The only remaining four-element choices among the five labels are $B_x,B_y$. Both are required to fill the region.

In the resulting dual the two stacked cells have degree one, forcing the two endpoints. Between $A_1$ and $A_3$ one route goes through $A_2$ and the other through $B_x,B_y$. With its forced endpoints a path can cover only one route.

To see the pendant-ring structure on these same coordinates, retain both stacked tetrahedra, cone the triangulated quadrilateral $xuvy$ (diagonal $xv$) to both poles, and fill the rest by $pqxy,pqxz,pqyz$. The last three cells are a ring about $pq$, touching the remainder only at $pxy,qxy$ and their subfaces. Removing $z$ retains the shared sector $pqxy$ in this particular mesh. The five-cell Hamiltonian mesh above uses a different subdivision of the smaller hull. This distinction matters for an inductive argument that accepts any Hamiltonian mesh from its recursive step.

The larger hull itself has the following Hamiltonian vertex mesh, recorded in path order:

$$
pqxz,\quad pqyz,\quad pqyR,\quad pvyR,\quad pqvR,\quad pquv,\quad pqxu,\quad pxuL.
$$

## Exact check

Run `python3 descent/pendant-obstruction.py` from the problem directory. The [checker](pendant-obstruction.py) computes the facets with integer determinants and uses affine circuits to test compatibility. It verifies both larger-hull subdivisions, checks every candidate tetrahedron against the fixed smaller mesh, exhausts path orders in its unique extension, and verifies a positive witness in a different full mesh. The conclusion concerns extensions that retain this specified mesh.

Nazeeh Abdul-Hadi selected the unrestricted question and required every counterexample to exclude all vertex-only tetrahedralizations. OpenAI Codex constructed and checked this local obstruction. Its verification uses exact Python arithmetic and a written argument.
