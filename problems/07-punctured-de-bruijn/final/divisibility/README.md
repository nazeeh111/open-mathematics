# Divisibility constraints on the spectrum

Let $n\ge3$, $N=2^n-1$, and let $s$ be a balanced binary word indexed by $\mathbb Z/N\mathbb Z$. Use multiplier normalization $s_{2i}=s_i$, as holds after rotation for every ideal word. In the unramified extension of $\mathbb Z_2$ of degree $n$, let $\zeta$ be the Teichmüller lift of a primitive element of $\mathbb F_{2^n}$. Use the Fourier coefficients
$$
c_e=N^{-1}\sum_i s_i\zeta^{-ie}.
$$
They are in $\mathbb Z_2$, since the unramified Frobenius takes $\zeta$ to $\zeta^2$ and permutes the sum by doubling. They are constant on doubling orbits. Let $B=\{e:c_e\text{ is odd}\}$ be the binary support from the [moment argument](../../moments/), and put
$$
P=\sum_{e\in B}X^e,\quad
E=\sum_{\{a,b\}\subset B,\,a\ne b}X^{a+b}
$$
in the cyclic ring modulo $X^N-1$. Doubling permutes $B$, giving $P^2=P+2E$ as an integer identity.

## Zero-sum triples have even vertex degrees

For an ideal word the two-point intersections are $2^{n-2}$ at nonzero lags and $2^{n-1}$ at lag zero. Fourier transformation gives
$$
c_e c_{-e}=2^{n-2}/N^2\qquad(e\ne0).
$$
In particular $B$ and $-B$ are disjoint, and $0\notin B$ by balance. For every $i$, $P(\zeta^i)\in\mathbb Z_2$ by doubling invariance, and it reduces modulo two to $s_i$. Squaring therefore gives $P(\zeta^i)^2\equiv s_i\pmod4$. Inverting the Fourier transform, which uses only units and division by the odd integer $N$, yields
$$
c_e\equiv [X^e](P+2E)\pmod4.
$$
If $n\ge4$ and $b\in B$, the exact product gives $v_2(c_{-b})=n-2\ge2$. Thus $[X^{-b}]E$ is even. This coefficient counts the unordered zero-sum triples of distinct elements incident to $b$. A pair counted there cannot contain $b$, since its other element would be $-2b\in-B$. Repeated elements in a zero-sum triple are ruled out by the same disjointness. Consequently the incidence vector of all triples has zero boundary over $\mathbb F_2$ when the boundary of each triple is the sum of its three vertices.

For opposite nonzero residues $e,-e$ both outside $B$, the parities of $[X^{e}]E$ and $[X^{-e}]E$ indicate whether the respective valuations are one. The valuations sum to $n-2$. For $n\ge5$ the two pair counts cannot both be odd. At order five exactly one is odd, and at order four both are odd.

## Higher divisibility and a finite exact test

Fourth powering gives a second coefficient formula, since $u^4$ reduces modulo 16 to the parity of $u$ for $u\in\mathbb Z_2$:
$$
c_e\equiv [X^e](P+2E+4PE+4E^2)\pmod {16}.
$$
More generally put $r=n-1$ and take $m=\max(r-2,\lceil\log_2 r\rceil)$. For even $u$, $u^{2^m}$ is divisible by $2^r$. For odd $u$, $u^{2^m}\equiv1\pmod {2^r}$, by the odd-square congruence modulo eight followed by repeated squaring. Hence with $C=P^{2^m}$ modulo $(2^r,X^N-1)$, the coefficients of $C$ are precisely the residues of $c_e$ modulo $2^r$.

For a balanced normalized binary word, ideality is equivalent to
$$
[X^e]C\cdot[X^{-e}]C\equiv 2^{n-2}\pmod {2^{n-1}}\qquad(0<e<N).
$$
The odd square $N^2$ is congruent to one modulo $2^{n-1}$. The constant-frequency equation follows from balance. For the converse, Fourier inversion gives the two-point intersection congruences at every lag, since $N$ is a unit. Each intersection count is between zero and $2^{n-1}$, and at nonzero lag only the interior target $2^{n-2}$ can give that residue.

## The quadratic-subfield projection

Write $n=2h$, $u=2^h$, $d=u+1$, and let $a_j=\sum_{i\equiv j\bmod d}s_i$. In the 2-adic transform above, the quotient frequencies are $Nc_{kN/d}$. Since $2^h\equiv -1\pmod d$, doubling invariance gives $c_{kN/d}=c_{-kN/d}$. At each nonzero quotient frequency their product therefore forces valuation $h-1$. At zero the valuation is $2h-1$. Fourier inversion on the odd quotient shows $2^{h-1}\mid a_j$.

There is a second proof in the ordinary complex Fourier transform. The projected counts are inversion invariant because $2^h=-1$ modulo $d$. Their nonzero-frequency transforms are therefore real, and ideality gives squared magnitude $2^{n-2}$, so each equals $\pm u/2$. At frequency zero the transform is $u^2/2$. By inversion, $2d a_j/u$ is a rational algebraic integer (a sum of integral multiples of roots of unity), hence is an integer. Since $d$ is odd, $u/2$ divides each $a_j$.

Each fiber has $u-1$ positions, so each count is either zero or $u/2$. The total weight $u^2/2$ requires precisely one empty fiber. Doubling permutes the fibers and its only fixed class is zero, so $a_0=0$. In the field model the normalized word vanishes on $\mathbb F_u^*$ and has $u/2$ ones on each other multiplicative coset of that subgroup. These counts alone give no higher intersection formula inside a coset.

[check.py](check.py) exercises the exact test on the three ideal order-eleven hyperoval words and the two nonideal normalized span words of order seven. It checks the quadratic-subfield projection directly on the ideal order-ten candidates. It also counts the zero-sum triples and their vertex degrees for each hyperoval word. These words have many triples, every vertex degree even, and an odd three-shift intersection verified by the existing [hyperoval checker](../../moments/certify.py). Thus the divisibility conditions derived from ideality allow nonempty even-incidence triple families, including ones that produce odd intersection parity. The window hypothesis would have to provide a further restriction to rule out such triples.

From this directory, run the following to reproduce [the output](results.txt).

    python3 -B check.py | diff -u results.txt -
