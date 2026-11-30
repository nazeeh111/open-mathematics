# A near-interval agreement support

At lengths $2p$ with $p=4q+1$, two of the largest residual sign spaces in the searches have, up to exchanging the two selectors, the agreement set
$$
 S=\{0,1,\ldots,p-2\}\cup\{p\}.
$$
The following restriction holds for this set at every $q\ge1$. There must be integers $a,b$ of the same parity as $q$ such that
$$
                       p=(a^2+1)^2+b^2.
$$
In particular the number of possible such half-lengths at most $X$ is $O(X^{3/4})$: there are $O(X^{1/4})$ choices for $|a|$ and $O(X^{1/2})$ for $|b|$. This is a restriction on the specified agreement support.

## Determining the partition

Use the [two normalized selectors](odd-fold.md) $S,T$ at length $n=2p$. Put $F=1+z^4+\cdots+z^{4(q-1)}$ and set
$$
 V=(1+z+z^2)F,\qquad U=z^3 F+z^{4q+1}.
$$
These indicators partition $S$. Over $\mathbb F_2$, they satisfy $UU^\dagger+VV^\dagger=1$, where the dagger replaces $z$ by $z^{-1}$. Indeed the left side is
$$
 1+(z^2+z^{-2})FF^\dagger+z^{4q-2}F^\dagger+z^{-4q+2}F.
$$
Use $(1+z^4)F=1+z^{4q}$ and $F=z^{4(q-1)}F^\dagger$ to cancel the last three terms. Thus $T_0=V+U^*$ (star denotes reversal in width $n$) obeys $ST_0+J_nV=z^{n-1}$ by expansion, using $S+S^*=J_n$. In particular $S$ is invertible modulo $J_n$ because $z$ is a unit there. Any selector $T$ for a complementary pair must obey the same product congruence. Both $T$ and $T_0$ have degree at most $n-1$ and constant coefficient one after normalization, hence must agree. The signed sparse rows therefore occupy exactly $U,V$.

## Four residue classes

Write the signed rows on these supports as
$$
 X=z^3 D(y)+\epsilon z^{4q+1},\qquad
 Y=A(y)+zB(y)+z^2 C(y),\qquad y=z^4,
$$
where $A,B,C,D$ are binary polynomials of length $q$ and $\epsilon=\pm1$. Their norm $XX^\dagger+YY^\dagger$ is the constant $p$. The powers congruent to $1$ modulo four give $BA^\dagger+CB^\dagger=0$. Multiplication by its reciprocal identity gives $AA^\dagger=CC^\dagger$ by cancelling the nonzero factor $BB^\dagger$ (equivalently take norms on both sides of $BA^\dagger=-CB^\dagger$).

Let $a,b,c,d$ denote the values of $A,B,C,D$ at one. In particular $c^2=a^2$. The residue-two part at $y=1$ gives $2ac+2\epsilon d=0$. The residue-zero part there gives $a^2+b^2+c^2+d^2+1=p$. Substitution proves the stated restriction. Both $a,b$ are sums of $q$ signs.

For example, $p=61$ would require a representation of 61 as the sum of the squares of 5 and 6, the only possible magnitudes, and neither 5 nor 6 is one more than the square of an odd integer. In contrast, $p=53$ passes with $|a|=1,|b|=7$ and $p=65$ passes with $a=0,|b|=8$. The remaining sign checks at those lengths involve further lag information.
