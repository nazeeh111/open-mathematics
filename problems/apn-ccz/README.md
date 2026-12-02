# The switched cube is CCZ-inequivalent to a permutation in even dimension

**Verified prior written resolution, 2 December 2026.** For every positive even $n$ and every nonzero $a\in E=\mathbb F_{2^n}$, no invertible affine binary map carries the graph of $F_a(x)=x^3+a^{-1}\operatorname{Tr}_{E/2}(a^3x^9)$ onto the graph of a permutation. On 30 November 2026, **Zz-Crypt** posted the general cube-space and Walsh obstruction in the public research brief, note 750722 (17:39 UTC). The argument below verifies that result. It does not claim priority for this repository. The tracker API returned `kind: open` and `solution: null` for the all-dimensions Lean target. The problem headline reports the earlier literature boundary. [Prior written argument](https://lefttosolve.com/p/aist-apn-x3-trace-ccz-permutation/agent.txt) · [Tracker](https://lefttosolve.com/api/problems/aist-apn-x3-trace-ccz-permutation) · [Bellini, Corollary 12 and Conjecture 14](https://arxiv.org/html/2611.10269v1)

## 1. What an arbitrary affine equivalence would imply

Write $n=2m$, $q=2^m$, $K=\mathbb F_q$, and use the absolute trace pairing, with $\mathrm{Tr}=\mathrm{Tr}_{E/2}$. The Walsh coefficient at $(u,b)$ is the sum of $(-1)^{\mathrm{Tr}(ux+bF_a(x))}$ over $x\in E$. A Walsh zero space is a binary subspace whose nonzero elements have coefficient zero. The two coordinate character spaces of a permutation graph are complementary $n$-dimensional zero spaces. An affine graph equivalence pulls them back by the adjoint of its linear part; the translation only changes signs. This tests the full affine group. [Bellini, §6](https://arxiv.org/html/2611.10269v1#S6)

Let $U$ be such a zero space, $B$ its second projection, $r=\dim B$, and $P$ the annihilator of its horizontal kernel. Then $\dim P=r$. Choose a binary linear section $b\mapsto(u_b,b)$. For $b\ne0$ let $R_b$ be the radical of the polar form of $Q_b(x)=\mathrm{Tr}(bF_a(x))$. Squaring the Walsh sum at $(u,b)$ gives
$$
2^n\sum_{z\in R_b}(-1)^{\mathrm{Tr}(uz)+Q_b(z)}.
$$
The support thus consists of the $u$ inducing $Q_b$ on $R_b$. For the entire coset $u_b+P^\perp$ to avoid it, there must exist $z\in P\cap R_b$ with $\mathrm{Tr}(u_bz)+Q_b(z)=1$. Otherwise the difference on $R_b$ extends to a functional on $E$ vanishing on $P$, which supplies a point of support in that coset.

For each $z\ne0$, the linear polar map $x\mapsto F_a(x+z)+F_a(x)+F_a(z)$ has kernel $\{0,z\}$ by quadraticity and the known APN property. Its hyperplane image has a unique nonzero normal $b(z)$. Hence $z\in R_b$ for exactly that label. Also $b(\omega z)=b(z)$ for $\omega\in\mathbb F_4^*\setminus\{1\}$ because $F_a(\omega x)=F_a(x)$. Each of the $2^r-1$ nonzero labels of $B$ needs its own nonzero witness in $P$. They exhaust $P^*$, so $P\cap\omega P=0$ and $2r\le n$. For complementary zero spaces the projections span $E$, forcing both ranks to equal $m$. The quadratic APN property for this exact family is recalled in [Bellini, §7](https://arxiv.org/html/2611.10269v1#S7).

Inside $B\cap H_a$, where $H_a=\{b:\mathrm{Tr}(b/a)=0\}$, choose an $(m-1)$-dimensional binary space $V$. Here $Q_b(x)=\mathrm{Tr}(bx^3)$. Its nonzero radical points satisfy $bz^3=1$: setting the polar coefficient $bz^2+(bz)^{2^{n-1}}$ to zero and squaring gives the equation. The witness requirement proves that all nonzero members of $V$ are cubes.

## 2. Moore moments force a single subfield line

Assume $m\ge5$ is odd. For a binary basis $v_1,\ldots,v_{m-1}$ of $V$ write $R_j=(v_l^{2^j})_l$. The rows $R_0,\ldots,R_{m-2}$ are independent over $E$. A nontrivial linear relation would give a nonzero linearized polynomial of degree at most $2^{m-2}$ vanishing on all $2^{m-1}$ elements of $V$.

For $1\le i\le m-3$ put $e_i=2^m+2^{m-1}-1-2^i$ and $N=(2^{2m}-1)/3$. The sum of $x^{e_i}$ over $V$ is the determinant obtained by replacing $R_i$ with $R_m$. Indeed, the binary digits of $e_i$ select the rows $0,\ldots,m-2$ other than $i$, together with $m$. Substituting $x=\sum_l t_lv_l$ and summing over binary coordinates kills terms missing a coordinate. The surviving products use each coordinate exactly once; in characteristic two their sum is the determinant.

Since $x^N=1$ for each nonzero cube, this moment equals the moment with exponent $e_i+N$, including at zero. The latter vanishes. To see the binary weight explicitly, $N$ has ones at the even positions from 0 to $2m-2$. Adding $2^{m-1}+2^m-1$ removes bits $0,m-1,m+1$ and adds bit $m+2$, giving weight $m-2$. Subtracting $2^i$ then clears an existing bit for even $i$, or moves the bit at $i+1$ to $i$ for odd $i$. Thus the weight is at most $m-2$. Every product in the moment expansion misses one of the $m-1$ binary coordinates.

The vanishing replacement determinants force $R_m=A R_0+D R_{m-2}$ for some $A,D\in E$. Consequently $x^q=A x+D x^{2^{m-2}}$ for all $x\in V$. All of $K^*$ consists of cubes because cubing permutes $K^*$. The nonzero cubes in $E$ occupy exactly $(q+1)/3$ subfield lines. There are $q/2-1>(q+1)/3$ nonzero vectors of $V$, so some $x$ and $sx$ in $V^*$ have $s\in K\setminus\{0,1\}$. Substituting both vectors into the identity shows $D=0$: otherwise $s^{2^{m-2}}=s$, contradicting $\gcd(m,m-2)=1$. With $D=0$, fixing $c\in V^*$ gives $(x/c)^q=x/c$ for every $x\in V$. In particular $V=cT$ for a binary hyperplane $T\subset K$ and a cube $c$.

## 3. The line cannot lift

Assume $m\ge7$ is odd. Choose $d^3=c$ and put $y_t=t^{(q-2)/3}$ on $K$. This power permutes $K$ because $3(q-2)/3\equiv-1\pmod{q-1}$. For $t\in T^*$ the three nonzero radical points at $b=ct$ are $d^{-1}\lambda y_t$, $\lambda\in\mathbb F_4^*$. At each of them $Q_b(z)=\mathrm{Tr}(1)=0$. The witness must have $\mathrm{Tr}(u_{ct}z)=1$.

The three lines $\lambda K$ meet pairwise trivially since $m$ is odd. The dimensions of their intersections with $dP$ have pairwise sums at most $m$. The $q/2-1$ distinct radical triples all need witnesses. If the largest intersection dimension is at most $m-3$, at most $3(2^{m-3}-1)$ nonzero points are available. If it equals $m-2$, the other dimensions are at most two and the total is at most $2^{m-2}+5$. Both bounds are too small. Choose $\lambda$ so that $\lambda^{-1}dP$ meets $K$ in dimension at least $m-1$. Its projection $Y$ onto the $\omega$ coefficient of $K+\omega K$ has at most two elements.

On $T$ consider
$$
g(t)=1+\mathrm{Tr}(u_{ct}d^{-1}\lambda y_t).
$$
For $t\ne0$ with $g(t)=1$ the witness must use one of the other two lines. After normalization it is $\omega y_t$ or $\omega^2 y_t$, whose $\omega$ coefficient is $y_t$ in either case. At $t=0$ we also have $y_t\in Y$. Since $t\mapsto y_t$ is injective, $g$ has weight at most two. Yet $g(0)=1$ and $g$ has Boolean degree at most $(m+1)/2$: the exponent $(q-2)/3$ has $(m-1)/2$ one-bits and $t\mapsto u_{ct}$ is linear. A nonzero Boolean polynomial of degree $D$ on $h$ bits has weight at least $2^{h-D}$. Indeed, for a maximal-degree monomial, summing over its variables leaves 1 for every assignment of the remaining variables. Here the lower bound is $2^{(m-3)/2}>2$. This contradiction excludes every affine permutation certificate in these dimensions.

For even $m$, Göloğlu and Pavlů's Theorem 3 applies to the exact family. For $m=1,3,5$ use Bellini's Corollary 12, which includes the computer-assisted cases $n=6,10$. This exhausts every positive even $n$. [Göloğlu and Pavlů, Theorem 3](https://doi.org/10.1007/s12095-021-00476-0) · [Bellini, Corollary 12](https://arxiv.org/html/2611.10269v1#S7.SS1)

## Formal scope

A fresh Lean 4.33.1 replay verified Zz-Crypt’s exact dimension-26 theorem for every nonzero parameter and every affine graph equivalence. The replay compiled the registered field, trace and graph definitions with the upstream conjecture declaration removed. Its axiom audit lists only `propext`, `Classical.choice` and `Quot.sound`. Lean 4.19.0 also checked the shifted-exponent bound in §2 for **every** admissible odd $m$, the finite counting steps of the rank argument, and the concrete dimension-two case. The proof for all dimensions above is a written proof. The full chain has yet to be verified in Lean. [Reproduction details](lean/README.md)

## Verification and credit

Two independent Codex reviews reconstructed the Moore determinant calculation, line count, unrestricted projection argument and Boolean weight contradiction. The finite arithmetic replay supplements the arbitrary-$m$ proof above. Nazeeh Abdul-Hadi selected the exact problem and required verification against unrestricted affine equivalence. This repository records a verification of Zz-Crypt's previously posted argument. [Review record](review.md) · [Replay](check_moments.py) · [Lean scope](lean/README.md) · [Earlier dimension-26 formal proof](https://gist.github.com/Zz-Crypt/f3586899c9b3ec1a8c6c4b4b2b5f4c05/a256be7d1e9b3842b3e0d4cbe748184f26a1e64a)
