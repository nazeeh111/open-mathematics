# A normalized tensor with four-site purities below 1/800

The [integer phase table](bell_exact.txt) gives an explicit vector in $(\mathbb C^6)^{\otimes8}$ such that on **all 70** four-site subsets
$$
\operatorname{Tr}(\rho_S^2)<1/800.
$$
Exactly six subsets, forming three complementary pairs, attain the AME value $1/1296$. The other 64 have strictly positive excess. All 35 balanced flattenings have [certified Schmidt rank 1,296](bell_rank.md). The table was obtained by rounding a [numerical search](bell_opt.md); the following certificate uses integer arithmetic.

## State and normalization

Pair consecutive sites. Put $\zeta=\exp(i\pi/3)$ and $D=53599=7\cdot13\cdot19\cdot31$. For each codeword of the [Bell construction](bell_search.md), take the coefficient $(a+b\zeta)/(36D)$ from the corresponding line of the table. The ordering is lexicographic on the four binary coordinates, then lexicographic on the four ternary coordinates. Each prime-sector Bell vector labeled $(x,z)$ has amplitudes $p^{-1/2}\exp(2\pi i yz/p)$ on $|y+x,y\rangle$ for $y\in\mathbb F_p$; combine the two prime factors at each endpoint via the local index $3b+t$. Every row satisfies $a^2+ab+b^2=D^2$. The 1,296 computationally specified products of Bell vectors are orthonormal, so their coefficients give squared norm one.

## Exact marginal test

For the 35 cuts retain the side containing site zero and set $r_S=1296\operatorname{Tr}(\rho_S^2)-1$. Complementary reductions have identical nonzero eigenvalues. In the three two-intact-pair cuts the matrix in the Bell bases is a phased permutation divided by 36. For each other cut compute the fibre overlaps from the [cut equations](bell_constraints.md), taking the first endpoint as the row of each Weyl matrix as in the construction. For displacement $d\ne0$ a summand is the product of the new phase, the conjugated old phase and a sixth root from the split Weyl matrices. After multiplication by $D^2$ it is an Eisenstein integer. If the fibre sum in these units is $u+v\zeta$, its squared modulus is $u^2+uv+v^2$.

For an all-split cut, summing these integer norms over displacements and dividing by $1296^2D^4$ gives $r_S$, by Weyl orthogonality. For a one-intact-pair cut, sum over the 36 possible intact labels and the nonzero displacements preserving the absent label, and divide by $36^3D^4$. Thus all cut results have common denominator $1296^2D^4$. The exact maximum and sum are
$$
\max_S r_S=\frac{14863040756214163331087}{24066573858478698972516}<\frac{31}{50},\qquad
\sum_{S\mid S^c}r_S=\frac{68394612293153532697828417}{3465586635620932652042304}<20.
$$
This gives the claimed purity bound because $(1+31/50)/1296=1/800$. Here a small positive residual still means the corresponding marginal fails the AME identity.

The [exact verifier](bell_exact.cpp) prints the cut masks and residual numerators, followed by their denominator, sum, maximum and zero count. Compile from this directory with a C++17 compiler supporting signed 128-bit integers.

```sh
c++ -O3 -std=c++17 bell_exact.cpp -o /tmp/ame86-bell-exact
/tmp/ame86-bell-exact bell_exact.txt
```

For this fixed denominator, each fibre sum coordinate has magnitude less than $2\cdot1296D^2$, fitting in signed 64 bits; all squared norms and their scaled aggregate fit in signed 128 bits. The verifier rejects a phase with incorrect norm or a table missing the stated bounds. The optional [rounding script](bell_round.py) selects a point on the exact norm circle for each numerical angle.

As an independent numerical check on this rounded table, assembling the computational-basis tensor and multiplying all 35 dense Gram matrices gave maximum excess 0.61758025232901 and total 19.735363586113. The fractions above are from the integer calculation.
