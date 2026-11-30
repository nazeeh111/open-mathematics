# Triples with simultaneous real encodings

**Theorem.** Every orthogonal maximally entangled triple in local dimension four whose encodings are real in common input and output bases is perfectly distinguishable on one copy with at most two classical messages and no additional shared entanglement. If the three real orthogonal encodings do not all have the same determinant, a single message suffices: there is a real common hollow ray, which extends to a one-way projective measurement basis.

The reality assumption is a common-basis assumption on all labels, not a separate change of basis for each gate. Normalize one encoding to $I$ by a common left multiplication. Pairwise Hilbert–Schmidt orthogonality is preserved. There are two orientation cases.

## Equal orientations

When the three original determinants agree, the two normalized gates lie in $SO(4)$. The magic-basis isomorphism identifies this entire group with two-qubit product gates $SU(2)\otimes SU(2)$, up to its two-element kernel. More explicitly, a fixed unitary change of basis takes every $SO(4)$ matrix to a product of two special-unitary qubit gates. This is the converse part of [Makhlin, Theorem 1](https://arxiv.org/pdf/quant-ph/0002045): local gates become real orthogonal in the displayed Bell basis, and their six-dimensional connected image is all of $SO(4)$.

Apply that same basis change to both normalized gates and the identity. The [product-unitary protocol](product-protocol.md) then supplies at most two messages. This step does not assert a real measurement basis or a one-message protocol for every equal-orientation triple.

## Mixed orientations: a real hollow ray

If the three determinants do not all agree, choose the label with the minority determinant as the reference. Both other normalized gates $W,V$ have determinant $-1$, and
$$
\operatorname{tr}W=\operatorname{tr}V=\operatorname{tr}(W^\top V)=0.
$$
We use real quaternion coordinates $\mathbb R^4=\mathbb H$, with inner product $p\cdot q=\Re(\bar p q)$. Write quaternion conjugation as $C(q)=\bar q$.

Every orientation-preserving real orthogonal map has the form $q\mapsto lqr$ for unit quaternions $l,r$. One elementary justification is that these maps form a connected subgroup of $SO(4)$ whose left and right imaginary generators span all six dimensions of $\mathfrak{so}(4)$; compactness and connectedness give the whole group. Composing with $C$, which has determinant $-1$, gives every orientation-reversing map. Thus write
$$
W(q)=a\bar q b,\qquad V(q)=c\bar q d
$$
for unit quaternions $a,b,c,d$.

The needed real identities, valid before imposing trace zero, are
$$
x\cdot(a\bar x b)=2(x\cdot a)(x\cdot b)-(a\cdot b)\|x\|^2,
\qquad \operatorname{tr}(q\mapsto a\bar q b)=-2(a\cdot b),
$$
and
$$
\operatorname{tr}(q\mapsto p q r)=4\Re(p)\Re(r).
$$
They follow by expansion in $1,i,j,k$. Consequently $a\perp b$, $c\perp d$, and
$$
W^\top V(q)=b\bar d\,q\,\bar c a,
\qquad
0=\operatorname{tr}(W^\top V)=4(b\cdot d)(a\cdot c).
$$
Thus either $a\perp c$ or $b\perp d$.

We can arrange the first alternative without changing the direction of the eventual protocol. If only $b\perp d$ is known, conjugate both gates by the same real orthogonal map $C$:
$$
CWC(q)=\bar b\bar q\bar a,\qquad
CVC(q)=\bar d\bar q\bar c.
$$
The first parameters now have inner product $\bar b\cdot\bar d=b\cdot d=0$. Alternatively transposing both gates swaps their two quaternion parameters, but this also swaps the two parties; common conjugation avoids that extra interpretation.

For an orientation-preserving common coordinate change $G(q)=lqr$, the two parameters of each odd gate transform by that same real rotation:
$$
G\,(q\mapsto a\bar q b)\,G^{-1}
\;=\;(q\mapsto (lar)\bar q(lbr)).
$$
Any ordered orthonormal pair can be moved to $1,i$ by such a rotation. We may therefore assume
$$
a=1,\qquad c=i,\qquad b\perp1,\qquad d\perp i.
$$

Consider the real subspace $E=\{x:x\perp1,\ x\perp d\}$. For every $x\in E$, the quadratic identity gives
$$
x\cdot Wx=0,\qquad x\cdot Vx=0.
$$
The vector $i$ belongs to $E$. Choose a real unit vector $y\perp1,i,d$; such a vector always exists in four dimensions, and lies in $\operatorname{span}_{\mathbb R}\{j,k\}$. Both $i$ and $y$ lie in $E$ and are orthogonal. This also covers the case $d$ is parallel to $1$, when $E$ has dimension three rather than two.

Put $p=b\bar d$ and let $p_i$ denote its coefficient along $i$. Since $\bar c a=-i$, the third quadratic form is
$$
f(x)=x\cdot\bigl(p x(-i)\bigr).
$$
At the first unit vector,
$$
f(i)=\Re((-i)p)=p_i.
$$
At $y$, use $y i=-i y$, $\bar y=-y$, and invariance of the real part under cyclic permutation:
$$
f(y)=\Re\bigl(\bar y p y(-i)\bigr)
=\Re\bigl(\bar y p i y\bigr)
=\Re(pi)=-p_i.
$$
The continuous form $f$ therefore vanishes somewhere on the unit-circle arc from $i$ to $y$ in their real plane. If $p_i=0$, an endpoint already suffices. At that unit vector $x$,
$$
x^\top Wx=x^\top Vx=x^\top W^\top Vx=0.
$$
All entries and $x$ are real, so these are the full complex inner products as well. Thus $x,Wx,Vx$ are pairwise orthogonal. The [hollow-ray completion theorem](hollow-ray.md) extends this ray to an entire one-way projective measurement basis. That completed basis is allowed to be complex; only the ray constructed here is asserted to be real.

This proves the mixed-orientation one-message result, including reducible and degenerate cases, and completes the two-message theorem for all simultaneous real triples. It does not cover arbitrary complex triples that admit no common real form. No novelty claim is made here.


## Recognizing the hypothesis from the input

Label phases have no physical effect. Given the normalized complex encodings $I,W,V$, the existence of common real bases up to label phases can be tested by sixteen complex linear systems. For each pair $\mu,\nu$ satisfying $\mu^4=(\det W)^2$ and $\nu^4=(\det V)^2$, solve
$$
 J=J^T,\qquad W^T J W=\mu J,\qquad V^T J V=\nu J.
$$
Test whether the solution space contains an invertible matrix. Equivalently, on a basis of that space test whether the determinant polynomial is identically zero. In the irreducible case any nonzero solution is invertible because its kernel is invariant under both relatives.

Necessity follows by transporting the ordinary symmetric bilinear form of a real orthogonal representation to the given basis. Taking determinants gives the two fourth-power equations. Conversely, if an invertible solution exists, $J^*J$ commutes with both relatives by unitarity and $|\mu|=|\nu|=1$. The polar factor $J(J^*J)^{-1/2}$ therefore obeys the same equations. It is a symmetric unitary: in a Takagi factorization $J=Q D Q^T$ its polar factor is $QQ^T$. Using $\bar Q$ as the new basis makes this bilinear form the identity. Rephase the two unitaries by inverse square roots of $\mu,\nu$; the resulting matrices in that basis are both unitary and complex orthogonal, hence real. For normalized encodings, allowing independent input and output basis changes gives the same criterion, since multiplying by the inverse of the transformed reference gate restores the identity and leaves simultaneous conjugation of the relatives.

## Exact identity checks

The standard-library snippet below checks the quaternion polynomial identities on basis coefficients. The quadratic test vectors recover every coefficient of a real quadratic form; the expressions are bilinear in $a,b$, or in $p,r$, so these finite checks verify the identities for arbitrary quaternion parameters. The continuity and group arguments are supplied in the proof above.

```python
from itertools import combinations

def add(a, b):
    return tuple(x+y for x, y in zip(a, b))
def star(a):
    return (a[0], -a[1], -a[2], -a[3])
def mul(a, b):
    a0,a1,a2,a3 = a; b0,b1,b2,b3 = b
    return (a0*b0-a1*b1-a2*b2-a3*b3,
            a0*b1+a1*b0+a2*b3-a3*b2,
            a0*b2-a1*b3+a2*b0+a3*b1,
            a0*b3+a1*b2-a2*b1+a3*b0)
def dot(a, b):
    return sum(x*y for x, y in zip(a, b))
basis = [tuple(int(i == j) for j in range(4)) for i in range(4)]
tests = basis + [add(a,b) for a,b in combinations(basis,2)]
for a in basis:
    for b in basis:
        for x in tests:
            assert dot(x,mul(mul(a,star(x)),b)) == (
                2*dot(x,a)*dot(x,b)-dot(a,b)*dot(x,x))
        assert sum(dot(x,mul(mul(a,star(x)),b)) for x in basis) == -2*dot(a,b)
        assert sum(dot(x,mul(mul(a,x),b)) for x in basis) == 4*a[0]*b[0]
print('Verified quaternion quadratic and trace identities exactly.')
```
