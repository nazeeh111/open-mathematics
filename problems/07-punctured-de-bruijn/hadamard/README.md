# Cyclic Hadamard columns and the window transition

The difference-set multiplier gives a linearity criterion in consecutive-window coordinates. Arbitrary Hadamard columns can label the states bijectively while the same multiplier acts nonlinearly. The window transition also gives exact formulas for the first two nonautomatic autocorrelations.

## Window coordinates and the multiplier

Let $q=2^n$, $N=q-1$, and $n\ge2$. Label the state at position $i$ by its forward window $x_i=(s_i,\ldots,s_{i+n-1})$. Include a zero state and extend the advance $T$ by $T(0)=0$. This is a permutation of the cube. The last bit at input $(x_0,y)$ differs from the last bit at input $(1+x_0,y)$, since the output prefixes coincide. Consequently
$$
T(x_0,\ldots,x_{n-1})=(x_1,\ldots,x_{n-1},x_0+g(x_1,\ldots,x_{n-1}))
$$
for a Boolean function $g$ with $g(0)=0$. Write $b_j(x)=(T^j x)_0$.

The weight of the word is $q/2$. If the correlation is ideal, the zero positions are a cyclic difference set of order $q/4$, larger than its intersection parameter $q/4-1$. For $n\ge3$, since $N$ is odd, the numerical-multiplier theorem gives a phase with $s_{2i}=s_i$. At $n=2$ the same phase exists by putting the singleton zero position at index zero. Use this phase for indices on the states. It induces the map
$$
E(x)=(b_0(x),b_2(x),\ldots,b_{2n-2}(x)).
$$
In fact $E(x_i)=x_{i/2}$, with division by 2 modulo $N$, and $E(0)=0$. In particular $E$ is a permutation, $E^n=1$, and $E\circ T^2=T\circ E$. For the difference-set multiplier theorem see [Turyn](https://doi.org/10.4153/CJM-1964-039-1).

**Claim.** For a normalized candidate under both hypotheses, $T$ is linear if and only if $E$ is linear.

If $T$ is linear, every $b_j$ is linear. For the converse, when $n$ is even, $b_n=x_0+g$ is one of the coordinates of $E$, so linearity of $E$ makes $g$ linear. When $n$ is odd, $b_{n+1}$ is one of the coordinates. The following argument works for every $n\ge2$ when $b_{n+1}$ is linear.

The difference of $b_{n+1}$ under flipping $x_0$ is the difference of $g$ under flipping its final input bit, evaluated at $(x_2,\ldots,x_{n-1})$. Linearity makes this difference a constant $c$. Write $g(z_1,\ldots,z_{n-1})=h(z_1,\ldots,z_{n-2})+c z_{n-1}$. Substitution gives
$$
b_{n+1}(x)=x_1+h(x_2,\ldots,x_{n-1})+c x_0+c h(x_1,\ldots,x_{n-2})+c x_{n-1}.
$$
If $c=0$, the surviving copy of $h$ must be linear. If $c=1$ and $h$ has a monomial of degree at least two, choose such a monomial with smallest first index. It appears in $h(x_1,\ldots,x_{n-2})$ and cannot occur in $h(x_2,\ldots,x_{n-1})$, since an original monomial with smaller first index would be required. This contradicts linearity. Thus $g$ is linear in both cases. A linear $T$ with the required nonzero orbit gives an m-sequence.

## An arbitrary choice of basis columns

The $q$ real functions $1,(-1)^{b_0},\ldots,(-1)^{b_{N-1}}$ form an orthogonal basis on the $q$ states if correlation is ideal. The nonzero-state inner products are the periodic correlations and the added zero contributes $+1$. Balance gives orthogonality with $1$. In this basis the multiplier permutes columns. Column permutation, orthogonality, and a bijective choice of $n$ binary columns do not imply linearity relative to those column labels.

For the general construction of such a choice, let $K=\mathbb F_{2^n}$, $F=\mathbb F_{2^m}$, and $k=n/m$. In the [GMW family](../families/README.md) columns are the bits
$$
x\longmapsto t\big(\operatorname{Tr}_{K/F}(a x)^r\big),\qquad a\in K^*,
$$
where $t$ is the trace from $F$ to $\mathbb F_2$ and $r$ is a unit modulo $2^m-1$. Take an $F$-basis $a_1,\ldots,a_k$ of $K$. For each $a_i$, choose $m$ columns with multipliers $c_1a_i,\ldots,c_m a_i$, where the $c_j^r$ form a binary basis of $F$. The relative trace pairing makes the $k$ relative traces a bijection to $F^k$. Raising each to power $r$ keeps it bijective. The $m$ binary trace evaluations with coefficients $c_j^r$ recover each raised trace, so the selected bits give all $n$-bit labels once.

An exact example uses $K=\mathbb F_2[X]/(X^6+X+1)$, $\alpha=X$, $m=3$, and $r=3$. The column with multiplier $\alpha^j$ has index $j$. The arbitrary column indices $(0,9,18,1,10,19)$ label all 64 states bijectively, with the first listed bit the low bit. The Hadamard row permutation induced by field squaring maps label $1$ to $57$, label $8$ to $48$, and label $1+8=9$ to $17$. The binary vector sum of $57$ and $48$ is $9$, so the permutation is nonlinear. Squaring induces inverse doubling on column indices because the defining bit is invariant under squaring. The consecutive columns $0,\ldots,5$ have a collision at field elements $5$ and $13$ in binary polynomial encoding.

## The first tests on the feedback table

Write $\chi_v(x)=(-1)^{v\cdot x}$, with binary mask $v$, and
$$
G(u)=2^{-(n-1)}\sum_{y\in\mathbb F_2^{n-1}}(-1)^{g(y)+u\cdot y}.
$$
The function composition operator $Uf=f\circ T$ has a simple Walsh update. For $v=(v',v_{n-1})$, with $v'=(v_0,\ldots,v_{n-2})$,
$$
U\chi_{(v',0)}=\chi_{(0,v')},\qquad
U\chi_{(v',1)}=\sum_u G(u)\chi_{(1,v'+u)}.
$$
The coefficient of $\chi_{(1,0,\ldots,0)}$ in $U^t\chi_{(1,0,\ldots,0)}$ is $(C(t)+1)/q$, where $C$ is the signed periodic autocorrelation. Hence lags $1$ through $n-1$ are automatic and
$$
C(n)+1=qG(0),\qquad
C(n+1)+1=q\sum_{a\in\mathbb F_2^{n-2}}G(a,1)G(1,a).
$$
For the second identity, after $n$ steps the terms have masks $(1,a,\epsilon)$ and coefficients $G(a,\epsilon)$. Only $\epsilon=1$ permits a return to $(1,0,\ldots,0)$ on the next step. Its return coefficient is $G(1,a)$. In particular lag $n$ forces $g$ to be balanced, and lag $n+1$ is a signed inner product of two slices of its Walsh transform.

The checker enumerates all invertible feedback tables fixing zero at orders four and five and retains every table with a full nonzero cycle. It tests these formulas against direct correlation. In order five, four distinct punctured cycles pass lags 1–10 and first fail at lag 11. The bit mask 0xe95f361, read from least significant to most significant bit for 31 positions, is one such cycle. Its feedback table is 0xed48, with the value of $g$ at a tail label stored at the bit with that index.

Run `python3 check.py` from this directory and compare [results.txt](results.txt). The [rank-two quadratic case](rank-two.md) gives further restrictions on signed return paths and a separate finite check. The linearity of $E$ in consecutive-window coordinates remains unproved.

## An equivalent nilpotence test

Restrict the Walsh update $U$ to the mean-zero functions and write $e=\chi_{(1,0,\ldots,0)}$. Delete the row and column for $e$ to obtain the principal compression $M$ on the other nonconstant Walsh characters. For a punctured cycle, $U$ has all the $N$th roots of unity as eigenvalues on the mean-zero space. The nonzero states carry the $N$-cycle representation, and the constant function removed from the full space removes the extra eigenvalue $1$ from the added zero state. Hence $\det(I-zU)=1-z^N$. The diagonal entry of the inverse, computed by taking its principal cofactor, gives the formal power-series identity
$$
\sum_{t\ge0}\frac{C(t)+1}{q}z^t
=\frac{\det(I-zM)}{1-z^N}.
$$
Thus ideal correlation is equivalent to nilpotence of $M$. The equivalent determinant condition is $\det(I-zM)=1$. For rank-two feedback, $M$ is the matrix of signed paths from the [quadratic analysis](rank-two.md) with the return mask removed. A directed cycle in its support need not force nonnilpotence, because determinant contributions can cancel.
