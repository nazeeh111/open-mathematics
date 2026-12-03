# A cyclic construction attempt over the rationals

The tensor of matrix multiplication can be written as the trilinear form
$T(A,B,C)=\operatorname{tr}(ABC)$. Its value on the first input $I$ is the
nondegenerate pairing $\operatorname{tr}(BC)$ of rank 16. We tested schemes
invariant under cycling the three arguments. Write $O(u,v,w)$ for the sum of
the three cyclic permutations of $u\otimes v\otimes w$. Each such orbit costs
three products. A rational multiple of a symmetric cube $f^{\otimes3}$ costs one.

## Exact restriction on a natural choice of planes

Let $x_{ij}$ denote entry $(i,j)$ and $d_i=x_{ii}$. In the space $H$ of
linear forms vanishing on $I$, take six planes spanned by
$(d_i-d_j,x_{ij},x_{ji})$ for $i<j$ and eight spanned by
$(x_{ij},x_{jk},x_{ki})$ for directed triangles up to cyclic rotation.
Each plane has dimension three. Mapping each simple tensor to the wedge of its
three factors takes $T$ to three times the sum of the 14 displayed wedges.
This follows by grouping the terms $x_{ij}\otimes x_{jk}\otimes x_{ki}$
according to whether they use one, two or three distinct indices.
The three bivectors from each plane, taken across all planes, are linearly
independent. The script verifies this last statement by rational elimination
and checks the wedge identity in all 560 coordinates. [Exact checker](cyclic_planes.py)

Choose $e=\operatorname{tr}/4$, so $e(I)=1$, and project each factor to $H$
along $e$. Suppose one cyclic orbit has three projected factors forming a
basis of each prescribed plane, with 14 orbits in total. Allow arbitrary
coefficients along $e$ in every lift and arbitrary additional symmetric cubes.
For an orbit with factors $u+a e,v+b e,w+c e$, its wedge has $e$-component
proportional to
$$
a\,v\wedge w-b\,u\wedge w+c\,u\wedge v .
$$
The wedge of $T$ has zero $e$-component and each cube has zero wedge.
Independence of the 42 bivectors forces $a=b=c=0$ in every orbit.
Evaluating on $I$ therefore kills all 14 orbits. Each remaining cube
contributes a matrix of rank at most one. At least 16 cubes would be needed,
whereas a 47-product scheme of this form can afford only five.

The same argument permits two orbits over one of the prescribed planes and
one over each of the other 13. All the singly used planes again have zero
lift coefficients. The two exceptional orbits use factors in the same
four-dimensional subspace spanned by their projected plane and $e$.
Their combined slice on $I$ has rank at most four. With only two cubes
available, this gives at most six of the required 16 dimensions.

## Search with variable planes

The recursive Strassen construction gives one cube and 16 orbits. The
[search](cyclic_search.py) checks the expanded integral seed against all 4,096
trace coefficients. For each orbit in turn it replaces that orbit by a cube,
perturbs all factors, then varies all 15 orbit triples and both cubes for
1,000 L-BFGS steps with an analytic gradient. These planes are free to leave
the configurations in the proof. The smallest Frobenius residual in the 16
runs was 0.978274873. None supplied a candidate for exact rational verification.
These finite searches leave unrestricted cyclic schemes and the original
47-product question open.

Run `python3 cyclic_planes.py` for the rational test. With NumPy installed,
run `VECLIB_MAXIMUM_THREADS=1 python3 cyclic_search.py` to reproduce the
[numerical residuals](cyclic-search.txt).
