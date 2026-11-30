# Three tests on relations among good powers

In the [split class-two affine construction](good-power-inputs.md), write $Q=V\rtimes S$ with $V=\operatorname{Mat}_2(\mathbf F_4)$ and $S=\mathrm{SL}_2(4)$. Take the regular relatively free exponent-eight kernel. For each determinant-one base translation $A$, the good power $(kA)^8$ has the same central value $f(k)$. Write the value group additively. The original construction succeeds exactly when $f(x_1)\ne0$, where $x_1$ is the regular generator at the group identity. A successful construction would disprove Kourovka 20.49. The earlier scaling argument covers higher kernel exponents.

**Two short words suffice.** Put
$$
j=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad h=\begin{pmatrix}1&1\\1&0\end{pmatrix}.
$$
Use $x_g$ for the regular generator indexed by the complement element $g\in S$. The target $f(x_1)$ is zero if and only if both $f(x_1x_jx_h)$ and $f(x_1x_h)$ are zero. The equivalence concerns the full relation group. Both word tests remain open.

## Explicit kernel statistics

By the [input reduction](good-power-inputs.md), the kernel input may be recorded in $\mathbf F_2[S]$, collecting each letter by its complement index and ignoring translations. For $g=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ put $\delta(g)=(\sqrt{ab},\sqrt{cd})^t$. In $\mathbf F_4$ square root means squaring. The determinant-one condition gives $\delta(gh)=\delta(g)+g\delta(h)$ by multiplication. On a binary sum $x=\sum n_g g$ define
$$
s=\sum n_g,\qquad M=\sum n_g g,\qquad v=\sum n_g\delta(g).
$$
Here $s$ is binary, $M$ is a matrix over $\mathbf F_4$, and $v$ is a column over that field. These linear statistics are the 13 coordinates of a surjective algebra map. Multiplication takes $(s,M,v),(t,N,w)$ to $(st,MN,Mw+tv)$.

For any fixed nonzero determinant, the full space of good powers modulo the previously certified even relations is identified linearly with the 19-dimensional binary span of
$$
P(x)=(s,\det M,sM,sv,\operatorname{adj}(M)v).
$$
The [finite checker](local-test/split-eight/covers/input_algebra.py) verifies that the 47 kernel basis vectors of the statistic map act by square-zero, polar-zero inputs in the even quotient. It lifts the 13 remaining coordinates to regular words and compares the above formula with the actual square tensors on all 8,192 inputs. The resulting linear correspondence has rank 19 in both directions for each of the three determinant representatives. Thus the identification accounts for all inputs and values. [Replay output](local-test/split-eight/covers/input-algebra.txt)

## Multiplication on the values

Write $P(x)=(s,D,L,p,q)$ and $P(y)=(t,E,N,r,u)$. Multiplication of inputs induces
$$
P(x)P(y)=(st,DE,LN,Lr+tp,Du+\operatorname{adj}(N)q).
$$
This follows from $\operatorname{adj}(M)M=(\det M)I$ and reversal of multiplication by the adjugate. The displayed product is bilinear over $\mathbf F_2$ since adjugation of two-by-two matrices is linear. It defines an associative unital algebra $B$ on the whole value space: associativity holds on the spanning elements $P(x)$ by input multiplication, and then follows by trilinearity. The identity is $P(1)=(1,1,I,0,0)$. Projection to the first three components gives a surjective homomorphism
$$
\pi:B\longrightarrow\mathbf F_2\times\mathbf F_4\times\operatorname{Mat}_2(\mathbf F_4)
$$
with square-zero kernel.

Let $J$ be the kernel of the additive map from $B$ to the good-power values after imposing **all** true bad-power relations. This map is well defined since all even relations used to define $B$ have already been certified. For $y\in\mathbf F_2[S]$, substitute a lift of $y$ for the orbit generator, equivariantly at every index. This fixes the quotient of each bad lift, preserves every bad law, and sends $P(x)$ to $P(xy)$. Consequently $J$ is closed under right multiplication by every $P(y)$, hence by all of $B$. Conjugation by $g\in S$ sends $f_A(k)$ to $f_{gA}(g(k))$. The determinants agree, so $J$ is also stable under left multiplication by $P(g)$.

The three coordinate idempotents of the product separate the right ideal $\pi(J)$ into its three component ideals. In the matrix component left multiplication by $P(g)$ is left multiplication by $g$. The binary span of $S$ is the whole matrix algebra: it is a subalgebra containing every $aE_{12}$ and $aE_{21}$ by adding $I$ to a transvection. Their products supply both diagonal positions. The matrix component is therefore a two-sided ideal and is either zero or the whole matrix algebra. The field components have this same zero-or-whole alternative.

It follows that **the original target dies exactly when relations in $J$ have nonzero projections in all three components**. Different relations may supply the three projections. Indeed, when all are present, $\pi(J)$ contains the unit. A lift in $J$ has form $1+r$ with $r^2=0$. Right multiplication by $1-r$ puts $1$ in $J$. Conversely, once $1\in J$, right stability gives $J=B$. [Lean verification of square-zero recovery](lean/PowerValueAlgebra.lean)

For the three-letter test word the statistics have $s=1$ and $M=I+j+h=E_{22}$, so its first and matrix components are nonzero. For the two-letter word $s=0$ and $M=I+h$ is invertible because $h$ has order three with no nonzero fixed vector. Vanishing of their two good powers therefore supplies all three components. The converse follows from $J=B$. The same reasoning sharpens the [four-idempotent reduction](good-power-inputs.md) to two retracts: $e_1+e_2$ has parity one and a nonzero rank-one matrix, and $e_1+e_3$ has parity zero and matrix $I$. Their kernel-generator bounds are 7,168 and 8,192.

The three projections can also test whether a restricted collection of bad laws suffices. On the complete [order-96 regular local model](local-test/split-eight/README.md), all three prescriptions are consistent. The [local checker](local-test/split-eight/regular_probes.py) reduces their singletons and polarizations for every determinant-one translation against the full local even span. The residual good values span six binary dimensions, with no conflicting prescription. The [512-point normalizer character](local-test/split-eight/five-cosets/README.md) gives a larger exact test of the parity prescription. Neither calculation establishes a global character.
