# Jointly monomial triples in local dimension four

**Theorem.** Every orthogonal maximally entangled triple in local dimension four whose encodings are monomial in common input and output bases is perfectly distinguishable on one copy with at most two classical messages and no ancillary shared entanglement. Every irreducible triple in this class has a one-message projective protocol. Some reducible triples require communication in both directions.

Common input/output changes and a common left multiplication preserve the discrimination problem and monomiality. Normalize the encodings to $I,W,V$. Here a monomial unitary has exactly one nonzero entry of modulus one in each row and column. Its permutation records the output index of each input column. The [hollow-ray completion theorem](hollow-ray.md) says that one vector $x$ for which $x,Wx,Vx$ are pairwise orthogonal extends to an entire one-way measurement basis. The [reducible-triple result](spectral-reduction.md) supplies at most two messages whenever $W,V$ share a proper invariant subspace.

## Different permutations

An input index is collision-free if the three permutation outputs there are distinct. Its computational basis vector is a hollow ray, regardless of the phases of the nonzero entries, so this case takes one message.

Suppose no index is collision-free and the three permutations are distinct. A relative permutation cannot have exactly one fixed point: its monomial trace would consist of one nonzero unit-modulus entry, contradicting orthogonality. A nonidentity permutation of four indices with any fixed point must therefore be a transposition, with exactly two fixed points. The fixed-point sets of the three relative permutations cover all four input indices, because every index has a collision. Consequently at least two relatives are transpositions.

The two selected edges in the three-label graph share a label. Make that label the identity, so the other permutations are two distinct transpositions. If their moved pairs overlapped, their relative permutation would be a three-cycle, with exactly one fixed point, which has just been excluded. They must therefore swap disjoint pairs. Both normalized monomial gates preserve these two coordinate planes, including their arbitrary entry phases. The triple is reducible and the two-message theorem applies.

## Coincident permutations

If two permutations coincide, normalize one of those labels to the identity. Their relative $W$ is diagonal, while $V$ is monomial. The possible permutation types of $V$ are the identity, a transposition, a double transposition, and a four-cycle; a three-cycle is excluded by its single fixed point. In the first three cases its coordinate orbits give a common proper invariant subspace for $W,V$. These cases are therefore covered by the reducible theorem.

It remains to treat a four-cycle. Relabel its indices cyclically, with subscripts modulo four, and write
$$
We_r=d_r e_r,\qquad Ve_r=c_r e_{r+1},\qquad |d_r|=|c_r|=1.
$$
The three relevant coefficient factors are, explicitly,
$$
We_r=d_r e_r,\qquad Ve_r=c_r e_{r+1},\qquad
W^*Ve_r=\bar d_{r+1}c_r e_{r+1}.
$$
The output index $r+1$ in the last coefficient is essential.

Since $W$ is traceless, its four diagonal phases can be paired antipodally, including multiplicities. To see this, their monic root polynomial has zero cubic coefficient. Its linear coefficient is also zero, since the sum of inverse phases is the conjugate of their sum. The polynomial is even, so its roots occur in opposite pairs.

Assign signs $\sigma_r\in\{1,-1\}$ to the four cycle edges according to their **output** diagonal phases: put $+1$ on one antipodal pair among the $d_{r+1}$ and $-1$ on the other pair. Then
$$
\sum_r\sigma_r=0,\qquad
\sum_r\bar d_{r+1}\sigma_r=0,\qquad
\prod_r\sigma_r=1.
$$
Choose a phase $\eta$ satisfying $\eta^4=\prod_r c_r$. Starting from $\xi_0=1$, recursively define
$$
\xi_{r+1}=\frac{c_r\xi_r}{\eta\sigma_r}.
$$
Every $\xi_r$ has modulus one. The product condition makes the recursion consistent after the full cycle. For the unit flat vector $x=\tfrac12\sum_r\xi_r e_r$, the individual clockwise edge contributions satisfy
$$
c_r\bar\xi_{r+1}\xi_r=\eta\sigma_r.
$$
Thus all three relative expectations vanish:
$$
\langle x,Wx\rangle=\tfrac14\sum_r d_r=0,\qquad
\langle x,Vx\rangle=\tfrac\eta4\sum_r\sigma_r=0,\qquad
\langle x,W^*Vx\rangle=\tfrac\eta4\sum_r\bar d_{r+1}\sigma_r=0.
$$
This gives a hollow ray and hence a one-message projective protocol. The single-cycle product condition used here must not be substituted for the separate consistency conditions of two disjoint cycles; double transpositions were handled by reducibility instead.

These cases exhaust jointly monomial triples. In particular, failure of the one-message construction can occur only in the reducible cases.

## An exact monomial triple requiring feedback

Let $z=(3+4i)/5$, and use Pauli matrices $X,Z$. The triple
$$
I_4,\qquad W=\operatorname{diag}(X,zZ),\qquad
V=\operatorname{diag}(Z,z^2X)
$$
is jointly monomial. The nonidentity permutations swap the first and last coordinate pairs respectively. All three pairwise Hilbert–Schmidt overlaps vanish: each two-by-two block of $W,V,W^*V$ is a phase times a traceless Pauli matrix.

Conjugating only the second block by the qubit Hadamard matrix gives
$$
W'=\operatorname{diag}(X,zX),\qquad
V'=\operatorname{diag}(Z,z^2Z).
$$
For a hypothetical hollow vector $(u,v)$, the three equations, after removing a nonzero overall factor from the third, are
$$
u^*Xu+zv^*Xv=0,\qquad
u^*Zu+z^2v^*Zv=0,\qquad
u^*Yu+zv^*Yv=0.
$$
The Pauli expectations are real. Both $\Im z=4/5$ and $\Im z^2=24/25$ are nonzero, so all three Pauli expectations vanish separately for $u$ and for $v$. For any qubit vector $a$,
$$
(a^*Xa)^2+(a^*Ya)^2+(a^*Za)^2=\|a\|^4.
$$
Hence $u=v=0$, a contradiction. A rank-one refinement of any one-way first POVM would require such a hollow vector, so no one-way protocol exists. The original encodings are symmetric under transpose, giving the same obstruction in the reverse direction. Nevertheless the common-plane protocol distinguishes this triple with two messages. Feedback is therefore necessary, not merely an artifact of a particular proposed measurement. This is a monomial instance of [Nathanson's phase-decorated Pauli family, Theorem 1 and Appendix A.1](https://arxiv.org/pdf/1310.4220).

For comparison, [Kribs–Mintah–Nathanson–Pereira, Proposition 2](https://arxiv.org/pdf/1612.03796) prove one-way distinguishability for orthogonal **phase-free permutation** encodings. Their proof uses the fact that a zero trace permutation has no fixed points. Arbitrary monomial phases can cancel at fixed points, as the example above demonstrates, so that result alone does not cover this theorem. No novelty claim is made for the complete classification here.

## A finite exact check of the permutation step

The following standard-library snippet checks the finite combinatorial assertion used above. The remaining arguments are the explicit identities in this note and the linked previously proved reductions.

```python
from itertools import permutations
from fractions import Fraction as Q

identity = tuple(range(4))
perms = list(permutations(range(4)))
fixed = lambda p: sum(p[i] == i for i in range(4))
def relative(p, q):
    inverse = tuple(p.index(i) for i in range(4))
    return tuple(inverse[q[i]] for i in range(4))

for p in perms:
    for q in perms:
        if len({identity, p, q}) != 3:
            continue
        relatives = (p, q, relative(p, q))
        if any(fixed(r) == 1 for r in relatives):
            continue  # impossible for an orthogonal monomial triple
        if any(len({i, p[i], q[i]}) == 3 for i in range(4)):
            continue  # already has a computational hollow ray
        transpositions = [r for r in relatives if fixed(r) == 2]
        assert len(transpositions) >= 2
        moved = [{i for i in range(4) if r[i] != i} for r in transpositions]
        assert all(not (a & b) for i, a in enumerate(moved) for b in moved[i+1:])

# Exact imaginary parts used in the feedback example.
re, im = Q(3, 5), Q(4, 5)
assert re*re + im*im == 1
assert im != 0 and 2*re*im == Q(24, 25) != 0
print('Verified permutation cases and exact feedback phases.')
```
