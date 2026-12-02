# Orbit weights and Sylow invariance

The [orbit-pair construction](../../../../square-span-obstruction.md) gives a character killing the bad eighth powers supported over each Sylow 2-subgroup and detecting the good target there. Its polarization prevents it from being invariant on the full relation module under that Sylow subgroup. This limits an attempted transfer of this family of characters to the global problem.

Let $P$ be a Sylow 2-subgroup of $Q$ and $B$ its plane of translation squares: the order-sixteen group of matrices whose columns lie in the common fixed line of the linear part of $P$. Use the graph with central vertices $Q$, the two coset vertex sets $Q/C_3,Q/C_5$, a positive directed $x$-edge at each group vertex, and spokes from each group vertex to its two cosets. The integral cycle lattice is the abelianization of the relation group $R$; every binary cycle lifts integrally. The action of $Q$ is by left multiplication, preserving labels and orientations.

Let $c_O$ be a binary weight on each $B$-orbit of edges, representing the Heisenberg functional $\chi$ on binary cycles with $\chi(x^2)=1$. On an integral cycle $A$ with binary residue $a$ the orbit-pair evaluation is
$$
f_c(A)=\sum_O c_O\left(\sum_{e\in O} A_e-2\sum_{e<f\in O}a_ea_f\right)\pmod4 .
$$
Here $f_c(A)$ is the value of the corresponding class-two character on the square of a kernel word with integral abelianization $A$. Changing the ordering of the edges does not affect the sum over unordered pairs. Its divided polarization $(f_c(A+B')-f_c(A)-f_c(B'))/2$ takes values in $\mathbf F_2$ and depends only on the binary cycles $a,b$. Explicitly it is
$$
p_c(a,b)=\sum_O c_O\left[\left(\sum_{e\in O}a_e\right)
\left(\sum_{e\in O}b_e\right)+\sum_{e\in O}a_eb_e\right].
$$

**The polarization determines every orbit weight.** For a chosen edge $e$ take two cycles $C,D$ and a nonzero $t\in B$ with $C\cap D=\{e\}$ and $C\cap tD=\varnothing$. Evaluating $p_c(C,D+tD)$ gives $c(e)$: the second cycle has even weight on every $B$-orbit, and the only surviving coordinate product is at $e$. Three cycle pairs suffice for all edges. The [certificate](cycles.json) gives their edge indices for the $x$ edge and the two spokes at the identity. Edges are numbered $3i+j$, where $i$ is the positive breadth-first vertex index in generator order $x,a,d$, and $j=0,1,2$ designates the edge type. For each of the three pairs, the [verifier](verify.py) checks even boundaries and the two intersection conditions, using for $t$ the smallest nonzero packed matrix of each of the five planes. For an arbitrary edge translate its type at the identity to that edge. The inverse translate of $B$ under conjugation is another of the five planes, so the transported certificate works.

If $p_c$ were $P$-invariant on cycles, equivariance and injectivity would give $gc=c$ for every $g\in P$, since $P$ normalizes $B$. But the two positive $x$-edges in the loop $x^2$ are exchanged by the identity-matrix translation $z\in P$. A $P$-invariant weighting would evaluate to zero on that loop, contradicting $\chi(x^2)=1$. Full $P$-invariance of the orbit-pair character would imply invariance of its polarization, so it is impossible. Adding a linear correction to $f_c$ leaves this argument unchanged. The calculation uses invariance on the full module. Invariance only on the bad powers, or a choice of another polar form, is a weaker condition.

## A direct test of twenty gauges

For distinct lines $L,M$ of $\mathbf F_4^2$, let $A=A_L+A_M$ be the columnwise decomposition and let $r(C,D)$ be the Heisenberg cross term pairing the first column of $C$ with the second of $D$. Use the binary vertex correction $g(A)=r(A_L,A_M)$. The resulting weight on an $x$-edge at $(A,h)$ is $r(A,h)+g(A)+g(A+h)$; the two spoke weights are zero. Indeed this gauge depends only on the additive matrix, which is constant along both odd generator steps. The weights represent the same central class because a vertex correction adds a coboundary. They are constant on translations with columns in $L$, as also checked on every orbit appearing in the replay.

For the twenty ordered pairs $(L,M)$ the [eleven listed words](canonical-sum.json) all have bad order-four images. For every one of the twenty gauges, the sum of the eleven corresponding eighth-power character values is two, equal to the value on $x^8$. Thus any linear combination of these gauges that kills the eleven powers kills the target too. This includes summing one chosen complementary-line gauge per plane.

From this directory run `python3 -B verify.py` and `python3 -B canonical.py`. The second verifier traverses every signed word on the actual directed $x$ edges and computes its orbit counts. The two calculations constrain the orbit-weight transfer construction; the later [ten-plane certificate](../fixed-parity/README.md) separates the target in the unrestricted class-two construction.


## Unrestricted weights on the five common-image planes

**No sum of orbit-pair characters on these five planes detects the target while killing the bad eighth powers.** This statement permits arbitrary, independently chosen coefficients $c_{B,O}\in\mathbb Z/4$ for every edge orbit $O$ of every common-image plane $B$. It includes the compatibility conditions that one might try to obtain by choosing different gauges or coset representatives for an odd-index transfer.

For a word $w$ of horizontal order dividing four, let $A_e$ be the signed coefficient of edge $e$ in the cycle of $w^4$, and let $d_O$ count the distinct edges in $O$ whose coefficients are odd. Its row consists of
$$
r_{B,O}(w)=\sum_{e\in O} A_e-d_O(d_O-1)\pmod4 .
$$
Dotting this row with $c_{B,O}$ gives the proposed sum of orbit-pair evaluations. There are $46{,}080/16=2{,}880$ edge orbits per plane and 14,400 coordinates in total. This family includes arbitrary mod-four orbit weights even when they do not represent the Heisenberg class.

In the [certificate](full-weights.json), `seeds` contains 115 signed words of horizontal order **exactly four**. Each record `[k,j,A,h]` in `sum` contributes $k$ times the row of the conjugate of seed $j$ by any word mapping to $(A,h)$. Its integral cycle is the left translate of the seed's integral cycle, since the two conjugating paths cancel, including their signs. The sum of all 10,463 terms equals the target row of $x^8$ in every one of the 14,400 coordinates. The search used packed mod-four Gaussian elimination and closed the rows under generator translations. Correctness of this equality depends only on the listed terms.

Run `python3 -B verify_full.py` to reconstruct both sides directly. The [verifier](verify_full.py) checks every seed's order, walks its fourth power on the Bass–Serre graph, translates the resulting signed edge counts, and evaluates the orbit formula separately on each term before summation. It also checks an explicit discrepancy before grouping: in the sum minus the target, the ungrouped linear coefficient of the $a$-spoke at $(A,h)=(0,20)$ is **one modulo four**. Therefore this certificate does not give the full-coordinate cancellation required to settle the group extension problem. [Recorded replay](full-weights.txt)

The five common-kernel planes are a distinct family, obtained by transposing the matrices defining the common-image planes. The verification routine supports both families through `square_planes`. Running `python3 -B verify_full.py --kernel` evaluates the same terms on the five common-kernel families of edge orbits. Their respective numbers of nonzero residual coordinates are 2,146, 2,206, 2,149, 2,179 and 2,191, so the same terms fail in each of those five systems. [Common-kernel check](full-kernel-check.txt)

The [ungrouped binary residual](residual-moments.md) of this certificate survives every odd sum of its conjugates. Its 60 quadratic moment vectors distinguish the multiplicities over the linear complement.

## Arbitrary ungrouped twice-linear corrections

A second identity rules out adding any term $2\ell(A\bmod2)$ to the preceding five-plane evaluations, for any binary linear functional $\ell$ on the full cycle space. Its sum agrees with $x^8$ both in the 14,400 orbit coordinates modulo four and in **every ungrouped edge coordinate modulo two**. In particular it satisfies all degree-two parity moments of the additive matrix bits. This strengthening uses a different set of bad words.

The search used the cyclic group $T$ of order five generated by the pure linear matrix with packed index 22. It added the rows on $T$-orbits of plane coordinates and edge coordinates, leaving 2,880 coordinates modulo four and 9,216 binary edge coordinates. The projected target was in the span at 8,000 sampled rows, with 954 odd and 6,248 even pivots. To recover the equality above the quotient, expand every term over all five translates. This gives the sum of the translates of the target on the right. The following explicit short-row correction recovers the target itself.

If $h$ is a bad involution with lift $u$, put $k=x^2\in R$. The integral cycles of $(ku)^4$ and $u^4$ differ by $2(1+h)[k]$, by taking the integral cycle class of $(ku)^2=k(uku^{-1})u^2$ and doubling. Conjugation on the cycle lattice is the $Q$ action. Both fourth-power cycles have even edge coefficients, so their orbit-pair terms vanish, and their difference has zero raw parity. It thus represents the difference between the target at the identity and its $h$-translate in this calculation. Each nonidentity element of $T$ is a product of two pure linear involutions (one can use its dihedral normalizer). Adding their translated differences gives the target difference for that element. Since five times the target is the target, subtracting the sum of these differences proves the lifted equality.

In [augmented.json](augmented.json), each `orbit_terms` record is expanded over the five left translates of its conjugator; `single_terms` records the additional individual corrections. There are 4,756 orbit records and eight individual records after combining duplicate corrections. Together they give 23,788 terms on 272 distinct seed words: 214 with horizontal order four and 58 with horizontal order two. From this directory run `python3 -B verify_augmented.py` for a direct [full-graph replay](augmented.txt). It checks horizontal orders and reconstructs the signed edge counts of each fourth-power word. Equality is verified separately on the five planes and at every one of the 46,080 ungrouped positive edges. The binary correction may be defined on cycles alone because each such functional extends linearly to graph chains.
