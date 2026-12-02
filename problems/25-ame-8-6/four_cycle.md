# Four-copy cyclic positivity

Let $C=(0123)$ act on the four copies at each site. This test uses the commuting subgroup $\mathbb Z_4^8$ acting by local powers of $C$. The moments are the expectation values of $\bigotimes_i C^{x_i}$ in $\psi^{\otimes4}$. Average over site permutations and computational-basis conjugation, which preserve the AME conditions. The moments then depend on the counts of the four labels, are real, and are invariant under common inversion. They are invariant under common translation because a simultaneous cycle of all copies fixes $\psi^{\otimes4}$. The 165 inventories reduce to 29 orbits.

## Moment equations

Center any label of multiplicity $m\ge4$ at zero by a common translation. The wiring then connects input copy 0 to output copy 0 at these $m$ sites. Contract those copies over these sites using the AME marginal on the complement, $6^{-(8-m)}I$. This removes source and target 0 from each local permutation. If the removed source and target were separate in a cycle, join the previous source of target 0 to the previous target of source 0. The remaining three copies have the corresponding spliced permutation moment, multiplied by $6^{-(8-m)}$. Use the exact contracted values and the largest-term feasible completion from the three-copy test.

The other moment rule covers inventories supported in a translate of $\{0,2\}$. On the sites labelled $2$, $C^2=(02)(13)$ swaps two independent pairs of copies. If there are $s$ such sites, the result is the square of their marginal purity, $6^{-2\min(s,8-s)}$. The verifier checks that all applicable prescriptions for each orbit agree.

## Exact positivity witness

Set all seven free moments to zero.
$$
 (0,2,3,3),\ (0,3,2,3),\ (1,1,3,3),\ (1,2,2,3),\
 (1,2,3,2),\ (1,3,1,3),\ (2,2,2,2).
$$
For a frequency vector $y\in\mathbb Z_4^8$, positivity requires the Fourier coefficient $\sum_x F(x)i^{x\cdot y}$ to be nonnegative. Dividing by $4^8$ gives the corresponding probability, and the probabilities sum to $F(0)=1$. Group the frequencies by their own inventories. The coefficient rows are obtained by expanding one linear polynomial $\sum_{a=0}^3 i^{a y_j} X_a$ per site. Each coefficient of the product multiplies the moment from the corresponding monomial's inventory.

Of the 165 frequency inventories, 122 coefficients are identically zero by the diagonal cycle symmetry. Across the other 43 the minimum unnormalized coefficient is exactly $868757365/272097792>0$. The same test also passes with the largest-term completion of the free four-copy moments. [Exact verifier](four_cycle.py).

This certifies compatibility of the stated contraction equations with positivity on the commuting local cyclic subgroup of the four-copy permutation algebra.
