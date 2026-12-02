# A common Pauli orbit of conditional states

Let $p=2$ or $3$. Split each local six-dimensional site into a bit and a trit. After discarding the other sector suppose the joint state on the eight $p$-level systems is a mixture
$$
\sigma=\sum_j w_j P_j |v\rangle\langle v|P_j^\dagger,
$$
where $v$ is any pure eight-site state, the $P_j$ are arbitrary products of local $p$-level Weyl operators, and the $w_j$ are probabilities. If the branch weights cannot be partitioned into $p$ groups of total weight $1/p$ apiece, **every perfect physical cut must already be perfect for $v$**. This applies in particular when all weights are rational with denominators coprime to $p$. Branch states need not be stabilizer states.

Indeed for any Pauli observable $Q$ of support in that cut, its expectation in $\sigma$ is its expectation in $v$ multiplied by $\sum_j w_j\omega_p^{e(j,Q)}$, where $e$ is the Pauli commutation exponent. For $p=2,3$ the convex combination of these roots vanishes only when all root classes have equal weight. Thus the multiplier is nonzero. A perfect physical cut has a maximally mixed $p$-level marginal, so all nonidentity Pauli expectations of $v$ on that subset must vanish. Pauli operators span the full matrix algebra there.

Neither prime sector can be four-uniform on all eight sites. For a hypothetical pure four-uniform reference the expectation of the positive product of the eight local two-copy antisymmetrizers, using factors $I-F_i$, would be $\sum_s(-1)^s\binom8s p^{-\min(s,8-s)}$. This is $-13/8$ for $p=2$ and $-32/81$ for $p=3$. The binary sector further inherits the published upper bound of 28 perfect complementary cut pairs. [Zhang et al.](https://arxiv.org/html/2411.12208v1)

For the [Bell encoding](bell_constraints.md), in particular, no phases of the form
$$
\lambda(b,t)=\alpha(b)\beta(t)\exp(2\pi i\,k(b)\cdot t/3)
$$
give AME, even for **arbitrary** unimodular reference phases $\alpha,\beta$ and arbitrary selector $k$. The 16 binary Bell-code labels are orthogonal and equally weighted. Conditional on one, the ternary state has reference phase $\beta$ multiplied by a code-label character. This character is implemented by physical products of qutrit Paulis: the first two Bell labels give the four independent coordinates of $t$, and conjugation of a Weyl matrix by a Weyl multiplies it by the corresponding commutation character. On a Bell vector this conjugation is a pair of local Weyls up to scalar. The common-orbit theorem applies since three does not divide 16. Dually, with arbitrary trit-controlled binary characters there are 81 equally weighted branches and every perfect cut is inherited from the binary reference. The theorem also applies to conditional decompositions outside this Bell encoding.

There is a separate alphabet restriction on the Bell phases. For any of the 12 completely forbidden binary Gram displacements in the [frequency audit](bell_constraints.md), two phase rows must be orthogonal on 81 columns. Even allowing arbitrary row and column rephasings, their pointwise ratios cannot all be roots of unity of order dividing $q^a$ for a prime $q\ne3$ (up to a common scalar). An integer polynomial counting a zero sum of such roots is divisible by the cyclotomic polynomial $\Phi_{q^a}$, whose value at one is $q$. It would follow that $q$ divides 81. In particular, no rephased real sign table can solve these Bell equations.
