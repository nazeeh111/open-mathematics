# Simultaneous growth of transitive blocks

**Partial theorem.** Fix a strongly connected tournament Q of order n ≥ 3 and a positive integer vector a indexed by its vertices. Replace each vertex i by a transitive chain of size k aᵢ, with cross-arcs oriented as in Q. On every directed cycle of Q, some edge has a boundary representative whose reversal decreases the expanded total for all sufficiently large integers k. The chosen edge can depend on the cycle and a, but is independent of k. When Q is regular and all chain sizes are equal, every boundary representative eventually decreases the total.

For an arbitrary nontransitive quotient the same conclusion on every directed cycle follows inside its strongly connected component. The expanded components are joined in the original forward condensation order, which an internal flip preserves.

This treats simultaneous growth along a fixed ray. The threshold obtained by the asymptotic argument is not an order bound for arbitrary tournaments.

## The path series

Let A be the adjacency matrix of Q, with rows at the tails of arcs. Fix an arc u → v and reserve the last vertex of u's chain and first vertex of v's chain as endpoints. Their residual capacities are reduced by one. Put \(y_i=e^{z_i}-1\), \(D=\mathrm{diag}(y_i)\). For allowed first and last interior block sets with indicator columns p and q, the exponential generating function of paths with nonempty interior, in the residual capacities, is
\[
 F_{p,q}(z)=e^{\sum_i z_i}\,p^T D(I-AD)^{-1}q .
\]
Indeed each interior word consists of maximal block runs following Q. A nonempty increasing run has exponential series \(e^{z_i}-1\); unused vertices have series \(e^{z_i}\). Assigning disjoint subsets of the ordered chain to the named runs leaves exactly one increasing sequence per run. Multiplying coefficients by the factorials of the residual capacities recovers the counts. This is also the series form of the [finite run enumeration](paley-chains.md).

For gained cycles choose \(p=1_{N^+(u)}, q=1_{N^-(v)}\). For lost cycles choose \(p'=1_{N^+(v)\cup\{v\}}, q'=1_{N^-(u)\cup\{u\}}\). In the second orientation the starting endpoint precedes its entire residual chain, and the terminal endpoint follows its entire residual chain. Nonempty interiors exclude the direct arc in both counts. Closing a path at the switched edge fixes rotation. Extracting the coefficient at \(ka\) after multiplying both series by \(z_u z_v\) accounts for the two reserved vertices. The factorial multiplier is identical in the ratio.

## A unique smooth critical point

For real \(t_i=\log z_i\), let \(\phi(t)=\log\rho(AD)\), with \(\rho\) the Perron root. This function is analytic with positive partial derivatives and positive definite Hessian. Here are the details. As a function of \(b_i=\log y_i\), the logarithm of the Perron root is convex: approximate it by \(m^{-1}\log(\mathbf1^T(AD)^m\mathbf1)\), the scaled logarithm of a sum of exponentials of linear forms. The limit follows by bounding the ones vector between two positive multiples of a Perron right eigenvector. Irreducibility gives simple Perron root and positive left and right vectors l and r normalized by \(l^Tr=1\). Differentiation in \(b_i\) gives partial derivative \(l_i r_i>0\). Each \(b_i(t_i)=\log\sum_{j\ge1}e^{jt_i}/j!\) has strictly positive first and second derivatives (mean and variance under the normalized summands). The Hessian chain rule therefore adds a strictly positive diagonal matrix to a positive semidefinite one.

Maximize \(a\cdot t\) on \(\phi(t)\le0\). The set is nonempty for all coordinates sufficiently negative. Each vertex i lies on a directed cycle, and the product of the \(y_j\) on that cycle is at most one on the feasible set, by the Perron eigenvector inequalities around it. Since \(\log y_j\ge t_j\), this implies \(\log y_i\le\sum_j\max(-t_j,0)\). If \(\max t_i\) tends to infinity, the left side at a maximizing coordinate grows as \(\exp(\max t_i)\), forcing \(a\cdot t\) to minus infinity. If the maximum stays bounded while the vector escapes to infinity, the same conclusion follows from positivity of a. Thus upper level sets are compact. The unique maximum is on \(\phi=0\) by positive partial derivatives and strict convexity; there the normal is proportional to a. Denote its positive coordinates in z-space by \(z^*\).

The denominator \(H=\det(I-AD)\) has a simple zero at \(z^*\), since eigenvalue one is simple and its derivative in every radial coordinate is positive. In the closed polydisk of polyradius \(z^*\), the inequality \(|e^w-1|\le e^{|w|}-1\) is strict on a boundary circle except at the positive real point (use the first and second Taylor terms). At any other point of the polydisk at least one column bound on \(|AD|\) is strict. Comparison with the irreducible positive-radius matrix implies \(\rho(|AD|)<1\). Thus the pole is strictly minimal. Locally solve \(\phi(t)=0\) as \(t_n=g(t_1,\ldots,t_{n-1})\). Its second derivative in a direction h is minus the Hessian of \(\phi\) on the tangent vector \((h,Dg\,h)\), divided by \(\partial_n\phi\). It is strictly negative for h nonzero. Analytic continuation to the imaginary logarithmic coordinates of the coefficient integral therefore gives a nonsingular phase Hessian; the linear critical-direction term does not affect it.

## Comparing the residues

The smooth-point coefficient theorem now applies on the direction a. For two series with this common denominator and nonzero numerators at \(z^*\), their coefficient ratio tends to the ratio of their numerators there. All common factors, including the endpoint monomial, cancel. This uses Theorem 3.5 of [Pemantle and Wilson, *Asymptotics of multivariate sequences I*, JCTA 97 (2002)](https://www2.math.upenn.edu/~pemantle/papers/p1.pdf).

At the pole the adjugate of \(I-AD\) is a common nonzero scalar times \(r l^T\). Consequently the limiting ratio of gained to lost cycles is
\[
 \frac{(p^TDr)(l^Tq)}{((p')^TDr)(l^Tq')}
 =\frac{\sigma_u}{\sigma_v(1+y_u)(1+y_v)},\qquad
 \sigma_i=\frac{r_i y_i}{l_i},
\]
where all variables are evaluated at \(z^*\). Indeed the forward factors are \(r_u,l_v/y_v\) by the right and left Perron equations, and the reverse factors are \(r_v(1+y_v),(l_u/y_u)(1+y_u)\). All are positive. Multiplication around a directed cycle cancels the \(\sigma\)'s. The product is strictly below one, so one fixed arc has limiting ratio below one and eventually has strictly fewer gained cycles than lost cycles.

If Q is regular of outdegree d and the sizes are equal, \(y_i=1/d\) gives Perron root one, constant positive left and right vectors, and equal normal coordinates even without vertex transitivity. Uniqueness identifies the critical point. Every ratio is then \(d^2/(d+1)^2<1\).
