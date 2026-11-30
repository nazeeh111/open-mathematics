# A denominator restriction for binary Golay pairs with prime odd part

**Theorem.** Normalize a binary aperiodic Golay pair of length $n=2^a p$, with $p$ an odd prime, by the rational delay-and-rotation recurrence below. If all its rotation parameters are dyadic rationals, then $p=5$. In fact, for $p\ne5$, at least one reduced parameter denominator has a prime factor $r\equiv1\pmod4$ that does not divide $n$.

This is a restriction on a construction and on the parameters of any possible pair. For example, a length-122 pair would require a parameter denominator involving an odd prime other than 61. Such denominators do occur in known Golay pairs.

## Normalization

Independently negate the two binary rows $X,Y$ to make both initial signs positive. Put $A=(X+Y)/2$ and $B=(X-Y)/2$. Their supports partition the entire index interval, with exactly one sign at each index. They satisfy $AA^\dagger+BB^\dagger=n$, where the dagger replaces $z$ by $z^{-1}$, and $A(0)=1$, $B(0)=0$. We work over the rationals. The delay-and-rotation formulation belongs to the filter-bank approach to complementary pairs. The argument here gives the precise normalization used in the theorem. [Budišin and Spasojević, *Filter bank representation of complementary sequence pairs*](https://doi.org/10.1109/Allerton.2012.6483289)

Suppose the vector has highest occupied index $L>0$. Its norm coefficient at lag $L$ forces $A_L=0$, so $B_L\ne0$. Put $q=B_1$ and define

$$
U=\frac{A+qz^{-1}B}{1+q^2},\qquad V=\frac{z^{-1}B-qA}{1+q^2}.
$$

The predecessor has constant vector $(1,0)$, degree $L-1$, and norm divided by $1+q^2$. Its top coefficient vector is nonzero because the rotation is invertible and $B_L\ne0$. Continuing gives the constant vector after $n-1$ steps. Reconstruction applies the stages in reverse order, each taking $(U,V)$ to $(U-qV,z(qU+V))$. Therefore

$$
n=\prod_i(1+q_i^2).
$$

## Integral stages and prime odd part

If every $q_i$ is integral, every intermediate vector is integral when reconstructed from the constant. Peeling in the opposite direction, if all current coefficients have magnitude at most one, both predecessor coordinates have magnitude at most $(1+|q|)/(1+q^2)$. For $|q|>1$ this is strictly less than one, impossible since $U(0)=1$. The cases $q=0,\pm1$ preserve the bound. Induction gives $q_i\in\{0,\pm1\}$ throughout and $n$ is a power of two.

Now assume every parameter is dyadic and $n=2^a p$. At least one parameter is nonintegral. For a reduced nonintegral parameter $u/d$ with $d=2^b>1$, the numerator $u^2+d^2$ of its norm is odd and greater than one. The product formula has no odd factors in any denominator, so there is exactly one such stage, its norm numerator is $p$, and every remaining norm is a power of two. For an integer parameter $j$, the only powers of two among $1+j^2$ come from $j=0,\pm1$ (reduce odd $j$ modulo 8 after squaring). If there are $k$ stages with $q=\pm1$, then

$$
p=u^2+d^2,\qquad k=a+2b .
$$

In reconstruction, expand the output as $F+(u/d)G$. In $F$ the exceptional stage sends $(U,V)$ to $(U,zV)$; in $G$ it sends $(U,V)$ to $(-V,zU)$. All other stages are the same. The two integer vectors $F,G$ each have constant norm $2^k$, since both choices at the exceptional stage preserve the norm. Integrality of the output implies $d$ divides every coefficient of $G$. The total sums of coefficient squares for $F$ and $G/d$ are $2^k$ and $2^a$ respectively. The output has $n$ occupied component-index positions, so

$$
2^a(d^2+u^2)=n\le |\operatorname{supp}F|+|\operatorname{supp}(G/d)|\le2^k+2^a=2^a(d^2+1).
$$

Hence $|u|=1$; every inequality is an equality. In particular $F$ has exactly $2^k$ occupied positions and $G/d$ has nonzero coefficients of magnitude one.

Each reconstruction path begins in component one at index zero. A stage $q=\pm1$ has two transitions of weight $\pm1$ from either input component, and every other stage of $F$ has just one transition. Entering component two incurs one delay. Thus exactly $2^k$ paths contribute to $F$, one per choice of the successive output components at the $k$ branching stages. Since there are $2^k$ occupied component-index positions, no two paths can end at the same position.

Index the paths of $G$ by the same choices at branching stages. At the exceptional stage the component is reversed instead of retained, and it stays reversed until the next branching stage. Partition paths according to their incoming component at the exception. Within either class the net change in final index from $F$ to $G$ is a fixed translation. If no branching stage follows the exception there is additionally a fixed change of final component. Consequently the terminal positions of $G$ are distinct within each class. At most two unit contributions can meet in any coefficient of $G$. Its nonzero coefficients have magnitude $d$, so $d\le2$. Therefore $d=2$ and $p=5$.

The bound is attained. A length-10 seed has nonzero parameters $-1,1/2,-1,1$ in peeling order. A binary pair at length $n$ in this dyadic class can be doubled by reconstructing $(A-B,z^n(A+B))$: one additional stage with parameter one and $n-1$ stages with parameter zero. The two components give one sign at every one of the $2n$ positions. This realizes each $2^a\cdot5$, $a\ge1$.

This counting argument also applies whenever there is just one parameter outside $\{0,\pm1\}$, without assuming the odd part of $n$ is prime. The reduced denominator must divide a power of two by the norm identity. In the nonintegral case it is $d=2^b$. Then $n=2^k(1+u^2/d^2)$, the energy of $G/d$ is $2^k/d^2$, and the same support bound forces $|u|=1$. The path argument again forces $d=2$. Thus a single exceptional stage gives the length-10 family and its doublings.

## A prime absent from the length

For arbitrary reduced parameters $u_i/d_i$ with $d_i>0$, the norm identity reads

$$
n\prod_i d_i^2=\prod_i(u_i^2+d_i^2).
$$

An odd prime dividing a denominator must divide some primitive sum of two squares on the right and is therefore $1\pmod4$. Suppose now that the only allowed denominator primes are $2$ and $p$. If $p\mid d_i$, its corresponding primitive norm numerator is coprime to $p$ and its only possible prime factor is 2. A primitive sum of two squares has 2-adic valuation at most one, which is impossible for $d_i\ge p$. Thus every denominator is dyadic. By the preceding argument this forces $p=5$, proving the stated restriction for $p\ne5$.

In fact a foreign denominator cannot appear at either end of the sequence of non-Hadamard stages. Write $D=\operatorname{diag}(1,z)$ and $H(q)=D\left(\begin{smallmatrix}1&-q\\q&1\end{smallmatrix}\right)$. If the parameters in peeling order are $q_1,\ldots,q_L$, the product $M=H(q_1)\cdots H(q_L)$ has columns $(A,B)^t$ and $(-B^*,A^*)^t$, with reversal exponent $L$. This follows by multiplying the stage matrices, starting with the identity at width one. Therefore $D M^t(1,0)^t=(A,-zB^*)^t$ has bounded integral coefficients and is obtained from the constant by the reversed, sign-negated parameter list, using $DH(q)^tD^{-1}=H(-q)$. Peeling stages with $q=0,\pm1$ preserves dyadic coefficients and the maximum coefficient bound one. The first parameter outside that set, equal to an available coefficient of the second component, is consequently dyadic and strictly between $-1$ and $1$. Apply the same argument to the reversed chain. Any trailing zero stages acting trivially on the initial constant may be omitted. For $p\ne5$ an odd foreign denominator must lie strictly between these two ends. At least three stages outside $\{0,\pm1\}$ are required.

## Two endpoint factors in the odd part

Let $m$ be the odd part of the length. If all parameters are dyadic and $m$ is neither 1 nor 5, at least two stages are outside $\{0,\pm1\}$ by the single-exception argument above. The first and last such stages each have a reduced parameter $u/2^b$ with $b\ge1$ and odd $0<|u|<2^b$, by the two endpoint bounds. Each contributes the odd norm numerator $N=4^b+u^2$. In the norm product all denominators are powers of two, so the product of the two endpoint numerators divides $m$, even if the numerators coincide.

For $m=65$ the possible divisors greater than one are 5, 13 and 65. The only admissible endpoint numerators are $5=4+1$ and $65=64+1$. Indeed $13=4+9$ and $65=16+49$ violate the endpoint bound, and the other powers of four give no new square differences. Both admissible factors are divisible by 5, but 25 does not divide 65. Thus at every length $2^a\cdot65$, any binary pair would have an odd prime in a reduced parameter denominator. In particular a search restricted to dyadic parameters cannot decide the next candidate, 130. The obstruction allows the known length $260=10\cdot26$: it constrains the rational parametrization of such a pair.

[Lattice.lean](lean/Lattice.lean) proves the integer-gate restriction from the recurrence and final coefficient bounds. It also checks the support-counting inequality which forces $|u|=1$ under the stated occupancy and energy identities. Rational normalization, the path argument and the foreign-prime conclusion are proved above.

[rational_lattice.py](rational_lattice.py) extracts all the parameters of both inequivalent length-10 seeds and the length-26 seed using exact fractions, reverses the recursion, and checks the norm product. The length-26 example includes denominators 5 and 37, both absent from 26. The input signs are from [Borwein and Ferguson, Theorem 1.2](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf). No priority claim is made for this parameter restriction.
