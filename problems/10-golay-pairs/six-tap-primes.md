# Six occupied coefficients at an odd prime

Suppose a pair of binary aperiodic Golay row polynomials satisfies $AW^*=\lambda BW$ modulo an odd prime $p$, with $\lambda^2=-1$, and $W$ has exactly six nonzero coefficients including its endpoints. Then
$$p\in\{5,13,17\}.$$
In particular **both modular filter orientations have at least seven occupied terms at every odd prime divisor greater than 17**. The theorem gives necessary conditions on a single filter and admits arbitrarily large exponents.

## The two finite restrictions

Write $d=\deg W$ and rescale the filter so that its constant coefficient is nonzero and the rows begin at $A_0=B_0=1$, adjusting the root if a row is negated. The degree-zero equation gives $w_d=\lambda w_0$. A common signed concatenation of copies preserves the modular coefficient equation and gives prefixes longer than $d$.

The [signed-block Gram construction](quaternary-rank.md) supplies six orthogonal unit-entry columns. Hadamard's bound on a nonzero six-row minor, and division of five column differences by $1+i$, give $p\le6^6/2^5=1458$. Also, for every common nonzero scalar, any Gaussian lift of its coefficient vector with odd total squared norm has squared norm sum at least $p$. Phases, permutations, and a common nonzero scalar preserve this test.

Group the support by distance from the nearest endpoint. The group at distance zero is the pair $0,d$. Other groups are reflected pairs $P$, single occupied positions on either side ($S$), and possibly one last group at the midpoint ($M$). If $P,S,M$ denote their numbers, $2P+S+M=6$. The eight possible orders appear in the transcript.

For a paired group, let $w_L,w_R$ denote the coefficients at $a,d-a$, respectively. In each coefficient equation the small delay $a$ contributes $A_{k-a}w_R-\lambda B_{k-a}w_L$. Write
$$x=w_R-\lambda w_L,\qquad y=w_R+\lambda w_L.$$
Once this delay is active its possible contributions are $\pm x,\pm y$; at its very first site its contribution is $x$. The large delay $d-a$ contributes $-\lambda y$ when it first becomes active. For a single inner term define $x$ to be its first small-delay contribution; subsequent small-delay values are $\pm x$. For a midpoint use $x=(1-\lambda)w_{d/2}$. The midpoint comes after all other small delays, so its possible contributions at later sites are unnecessary for generating the remaining small groups.

Normalize the endpoint pair to $(x,y)=(0,1)$ by scaling. The signed attainable sums of earlier groups include all actual earlier-delay contributions at the activation of the next group. Thus its new $x$ must equal such a sum up to sign. The program enumerates signed sums exactly, with each residue stored up to its negative. For a pair, enumerate the new $y$ independently up to sign, excluding $x=\pm y$ because both taps are occupied. Under this normalization the original coefficient vector, after a common factor two and individual changes of fourth-root phase, consists of $x+y,x-y$ per pair, $2x$ per single, and $(1+\lambda)x$ at the midpoint. Flipping the sign of a paired coordinate interchanges or negates the two raw coordinates. Thus all sign choices removed by normalization yield the same unordered raw phase class, and the later signed sums remain unchanged.

At the final group of $PPP$, use its large-delay activation as well. At this site all three small delays are active and the two other large delays have yet to begin. Therefore
$$\lambda y=a+u,\qquad u\in\{x,-x,y,-y\},$$
where $a$ is a signed sum from the first two real groups. Up to sign, the choices reduce to $(a\pm x)/\lambda$ and $a/(\lambda\pm1)$. The denominators are nonzero. The choices contain every actual coefficient. Dropping constraints on sums or choices shared between different sites only enlarges the enumeration. Replacing $\lambda$ by $-\lambda$ permutes the allowed signs and denominators; $1-\lambda$ differs from $1+\lambda$ by a fourth-root phase. Equivalently, taking the normalized reciprocal filter and interchanging the words exchanges the two roots and the two single placements.

## Exact calculation

For each generated raw vector and each scalar modulo phases, compute the cheapest even- and odd-parity lift of every coordinate. Truncation at $p$ suffices. Starting with even cost zero and odd cost $p$, combine coordinate costs by minimizing over the two possible parities. Reject as soon as some scalar gives an odd cost below $p$. This tests a necessary condition on the original **Golay** input. The prefix part uses only its modular word equation.

There are 113 split primes within the bound, 904 prime/order combinations and 15,334,272 completed coefficient choices before deduplication. The remaining raw phase classes number one at 5, four at 13, three at 17 and one at 29. The classes may occur in multiple orders. At 29 the class is represented by $(1,1,2,4,6,8)$. Survival does not establish that there is a Golay word for any of these coefficient vectors.

~~~sh
mkdir -p .fold-run
c++ -std=c++17 -O3 six_tap_primes.cpp -o .fold-run/six-tap-primes
.fold-run/six-tap-primes 5 1458 > .fold-run/six-tap-primes.txt
cmp certificates/six-tap-primes.txt .fold-run/six-tap-primes.txt
~~~

The [transcript](certificates/six-tap-primes.txt) records each prime, order, number of choices and all surviving classes. The enumeration uses integer field arithmetic. The [short-lift theorem in Lean](lean/QuaternaryPolynomialLift.lean) starts from the ordinary polynomial filter equation and the original complementary binary words. The prime-by-prime enumeration runs outside Lean.

## The prefix test at 29

For the class $(1,1,2,4,6,8)$ normalize $A_0=B_0=1$, $w_0=1$, and take $\lambda=12$. The other root reduces to this case by interchanging $A,B$ and taking the normalized reciprocal of $W$. To regenerate the raw cases, list each single term on its actual side $L$ or $R$. At the activation of a new small delay, let $t$ be a possible total from all strictly earlier delays, with contributions from a group $(x,y)=(w_L,w_R)$ equal to $a y-\lambda b x$, $a,b\in\{-1,1\}$. The new contribution is $y-\lambda x$. Enumerate the occupied choices with $y-\lambda x=-t$, and propagate the unrestricted signed totals. At a midpoint $x=y$. At the subsequent large-delay activations require $x-\lambda y=-t$ instead. Testing the actual coefficient phase class leaves 3,040 ordered possibilities, including both placements of each single term. Some delay tests treat signs from different equations as independent. This preserves every actual word.

Represent a normalized shape by its successive positive gap sizes $g_i$ from zero to the midpoint. Without a midpoint, the final $g_i$ is the whole central gap. With a midpoint it is the final gap up to the occupied midpoint. Each delay is a linear form with integer coefficients on this open positive orthant. The formal degree $D$ has coefficients two on all doubled gaps and one on a single central gap. A query at a coefficient vector $v$ uses zero letters for strictly negative $v-e$, the two $+1$ signs at $v=e$, and unknown binary signs for positive $v-e$. For a site used in the core the sign of each tested difference is fixed throughout the orthant: all nonzero coordinates of that difference have the same sign. Use the same two variables at every occurrence of an identical positive vector. Actual coincidences between unequal vectors at a particular spacing give additional constraints. A contradiction in these relaxed equations therefore excludes every positive spacing in the orthant.

The sign character $u\mapsto(-1)^{u\cdot h}$ transports formal row variables and sends $w_e$ to $(-1)^{e\cdot h}w_e$ when $D\cdot h$ is even. It multiplies every coefficient equation by one common sign and fixes the normalization at the origin. Taking the least coefficient list in each orbit leaves 340 formal classes. Each of the [300 first-stage cores](certificates/six-tap-29-cores.json) specifies its exact query vectors. The [replay](six_tap_boundaries.py) constructs the modular equations and translates the left and right partial sums of each row into bits for their residues. It obtains a fresh LRAT proof and checks the unit-propagation implications through the empty clause. The 40 residual classes all have four singleton interior terms and no midpoint.

A character on a free gap lattice may cease to be defined after a new equality of gaps. For any calculation on a smaller chart, restore the raw coefficient vectors belonging to a residual orbit before renormalizing. The same rule applies to further equalities between chart parameters.

## Complete exclusion at 29

Partition positive gap assignments by the weak order of the five gaps. For an order with $m$ distinct sizes write the least size and the $m-1$ successive positive increments as $h_0,\ldots,h_{m-1}$. Then every gap is a partial sum of the $h$'s. Every positive gap tuple belongs to exactly one such ordered partition. Restore the raw coefficient vectors in the residual unrestricted orbits and redo the character normalization in each chart. There are **58,240** chart and coefficient cases. In order of increasing $m$ the counts are 640, 9,600, 24,000, 19,200, and 4,800.

In the new coordinates the delays $e_0,\ldots,e_k$ of $W$ and $W^*$ are componentwise ordered. In each interval use all integer coefficient vectors in the coordinate box $e_j\le v\le e_{j+1}$. The sign of every $v-e_i$ is fixed in the open positive orthant. For each query enumerate every local binary sign tuple satisfying its modular equation. Represent signs by bits and deduce affine parity equations from the orthogonal complement of the span of the differences of the allowed tuples. Check every deduced parity equation directly on every locally allowed tuple. Elimination across the shared sign variables rejects the chart when these necessary equations give $0=1$.

Some charts use extra certified query vectors or a further split at $h_i<h_j$, $h_i=h_j$, $h_i>h_j$. On either strict branch subtract the smaller positive coordinate from the larger. On the equality face substitute the same coordinate for both. **At every split** restore the entire parent's coefficient orbit before normalization in each child. This covers the characters that cease to be available when two parameters coincide. Extra queries are checked for fixed sign relative to every tap before use. For a recorded LRAT leaf the verifier rebuilds the stated core of modular equations, obtains a new proof, and checks its unit-propagation derivation. The checks require 58,685 affine leaves, 206 three-way splits, and 164 LRAT leaves on the charts. Together with the unrestricted cores these cover both roots and all positive integral spacings. Thus **29 cannot occur**, completing the six-term theorem.

To replay the [chart records](certificates/six-tap-29-charts.json) and [unrestricted cores](certificates/six-tap-29-cores.json), use Python with assertions enabled and the CaDiCaL supplied by the project's pinned Lean installation. The proof checker uses ordinary Python integer arithmetic. No discovery search or choice of sample spacings is required.

~~~sh
python3 six_tap_charts.py certificates/six-tap-29-cores.json certificates/six-tap-29-charts.json
~~~

The unrestricted length conjecture and existence at length 164 remain open.

## Additional restriction at 17

At $p=17$ a Golay-compatible six-term filter must have **degree at least 28 after dividing its exponents by their common spacing**. Write the original support as $0,i,j,k,l,d$. If its exponents have a common divisor $g$, grouping the two binary words by their index modulo $g$ gives ordinary modular words for the compressed filter in every nonempty residue class. Simultaneously negating both sign rows preserves the equation. A positive word can be repeated as often as required. Thus an impossibility for the normalized positive word excludes arbitrary common dilations. The Gaussian short-lift screen is applied to the original Golay input; the decimated rows need only satisfy the modular equation. If a decimated channel begins with opposite signs, change the sign of the second row and change the selected root. Equivalently, retain the channel containing index zero, whose normalized signs are already $(1,1)$.

For each degree $5\le d\le27$, enumerate all four distinct interior exponents with gcd one together with $d$. Identify the ordered shell shape and use all admissible **raw** coefficients for that shape. The input generator gives 11,872 coefficient lists across the shapes; it applies the shell conditions at every delay and the short-lift test. It retains each actual left/right placement. For each support and coefficient list, the prefix search starts at $(1,1)$. At the next unfilled index $j$ compute the residual $c$ using only earlier positions and zeros outside the word. The missing contribution is $4(A_j-B_j)$ modulo 17. For $c=0$ there are two equal choices. For $c=\pm8$ there is one opposite choice, and any other value kills the branch. The program attempts to reach $3d+2$ positions. It records the entire filter for separate checking if the branch reaches that target or if the search exceeds 40,000 nodes. An actual finite word would extend to the target by repetition.

This gives 18,572,384 support/coefficient inputs. Of these, 8,578 are passed to the [cluster and direct-prefix proofs](six-tap-17-clusters.md). Every one is excluded, so no threshold is used as a negative decision. The [compressed native transcript](certificates/six-degree17-capped.log.gz) lists the per-degree totals and the exact inputs sent for separate proof.

~~~sh
python3 six_tap_degree17.py .fold-run/six-degree17
python3 six_tap_clusters.py
~~~

If the six positions form [two translates of a three-point arithmetic progression](ternary-trinomials.md), only the prime five is possible. This statement covers both separated and interleaved triples and is sharp at length ten.
