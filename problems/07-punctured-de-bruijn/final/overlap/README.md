# Overlapping commuting swaps at order 15

Let $K$ be the field defined by $X^{15}+X+1$ and let $\alpha$ be the residue of $X$. The [trace-window construction](../flat/escape15.py) uses labels $x\mapsto(\operatorname{Tr}(\alpha^j x))_{j=0}^{14}$. Let $b_j$ be the unique element whose label is the $j$th coordinate vector and set $v_j=\alpha^j b_j$. Let $H$ be the Frobenius-closed additive span of all $v_j$. This test takes $E$ to be a union of Frobenius orbits of additive $H$-cosets, with $0\notin E$ and $|E|<2^{13}$.

Flipping bit $j$ at points with $\alpha^j x\in E$ defines an involution $\pi_j$ on $K$ that translates by $b_j$ on those points and fixes the other points. Its support is invariant under its own translation because $v_j\in H$. It changes only coordinate $j$. The maps $\pi_j$ and $\pi_k$ commute exactly when each preserves the other's support. To see necessity, compare coordinate $j$ of the two compositions, which makes membership in the support of $\pi_j$ invariant under $\pi_k$. Comparing coordinate $k$ gives the reverse invariance. Sufficiency follows by adding the two prescribed translations in either order.

Writing $x$ for a point of $E$ before rescaling, the requirement that $\pi_j$ preserve the support of $\pi_k$ becomes
$$
\mathbf 1_E(\alpha^{k-j}x)=\mathbf 1_E(\alpha^{k-j}(x+v_j)).
$$
Thus, if orbit $i$ contains $x$ and orbits $a,b$ contain the two scaled points, select either both of $a,b$ or neither whenever $i$ is selected. The checker adds the implications $i,a\Rightarrow b$ and $i,b\Rightarrow a$ for all such points and pairs. Orbit zero is forbidden. When all swaps commute, each preserves the support of every other swap, so the composite flips exactly the prescribed coordinates at the original point; it supplies the windows of the toggled word. The composite is a permutation fixing zero.

For each seed orbit the checker first computes its least Horn closure and discards it if the closure contains orbit zero or reaches the size cap. Any larger set containing such an orbit is impossible, since imposing more seeds can only enlarge closure. For a surviving state, it extends by the least selected undecided orbit, forbidding candidates already skipped on the branch. After each inclusion it propagates until closed and discards any resulting conflict. Every admissible union appears on the branch of its successive least selected undecided orbits. Each surviving toggled word is checked directly for span and ideal autocorrelation.

Of the 71 nonzero orbit variables, only one has a singleton closure satisfying the cap and zero restriction. Its closure contains only itself. This leaves precisely the empty switch and the previously observed disjoint switch of size 96. The latter has 32,767 distinct nonzero windows and fails ideal autocorrelation at 8,876 lags. Its first failure is signed correlation `-193` at lag 15. Allowing pairwise commuting overlaps therefore adds no candidate at this order and size bound.

Pairwise commutation is an exact requirement for this family of coordinate swaps. The broader class in which the simultaneous coordinate change is bijective without pairwise commutation is outside this enumeration.

Run `python3 -B check.py | diff -u results.txt -` from this directory.
