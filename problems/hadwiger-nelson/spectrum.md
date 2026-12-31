# An obstruction for an entire class of spectra

A finite test on colour proportions uses a few prescribed frequencies, radii or kernels. Here is a different use of the angular geometry. It excludes an unbounded collection of frequencies at once and permits a jump of the correlation at zero.

Let $p(r)$ be the probability that two points of distance $r$ agree in a six-label random colouring. It suffices to have these probabilities on pairs in the rational plane. No joint measurability in the point variable is assumed. Consistent finite-dimensional laws suffice by the usual product construction. The same argument works for a deterministic colouring averaged over an invariant mean, by restricting the resulting finite laws to the rational points.

**Theorem.** Suppose $p(1)=0$ and
$$
 p(r)=\int_{[0,\infty)}J_0(tr)\,d\mu(t)\qquad(r>0)
$$
on the required distances, for a nonnegative measure of mass at most one. Then necessarily
$$
 \sum_{n\ge0} \sqrt{2^n\,\mu([2^n,2^{n+1}))}=\infty . \tag{1}
$$
In particular no such measure has a finite moment of order $1+\epsilon$ for any $\epsilon>0$. The diagonal remains $p(0)=1$ regardless of the mass of $\mu$.

An atom at zero frequency includes any constant term. The missing mass $1-\mu([0,\infty))$ is sometimes called escape mass. The conclusion excludes every bounded spectrum, with any escape mass. This differs from the [translated-kernel bound](proportions.md), where the extra noise can have nonzero spatial range. In particular (1) does not on its own reject all short-range bumps.

## Random local proportions

Denote by $q(r)$ the continuous Bessel integral including at zero. Represent the random label at a rational point $a$ by its coordinate unit vector $Z_a\in\mathbb R^6$. For each real point $x$ take the average of $N$ such vectors at distinct rational points within $1/N$ of $x$. These averages converge in $L^2$ on the probability space, to a random probability vector $f(x)$. Indeed the expected dot product of two averages at $x,y$ tends to $q(|x-y|)$, since repetitions across samples contribute an error at most $1/\max(N,M)$ for samples of sizes $N,M$. For $y=x$ this proves the Cauchy property by expanding a square. The simplex is closed, so its values persist in the limit.

The map $x\mapsto f(x)$ is continuous into $L^2$. Use a jointly measurable representative, for instance by piecewise constant approximations on finer grids and taking a subsequence with summable $L^2$ errors on compact sets, uniformly in $x$ there. This can be done on successively larger disks by uniform continuity. At every fixed $x$ the approximants then converge almost surely to $f(x)$. Use any simplex value in the exceptional cases. We have
$$
 \mathbb E\, f(x)\cdot f(y)=q(|x-y|).
$$
In particular by nonnegativity, Tonelli's theorem and $q(1)=0$, almost surely the field has
$$
 f_i(x) f_i(x+e)=0\quad\text{for all }i,\quad dx\,d\sigma(e)\text{-almost everywhere}. \tag{2}
$$
Here $\sigma$ is uniform probability on the unit circle. This use of the pair laws does not transfer higher correlations.

## Smoothing just once

Write $g_i=Mf_i$ for the circular averages at unit radius. We show that convergence in (1) gives continuous representatives for all six $g_i$, almost surely. Use the convention $\widehat\phi(\xi)=\int\phi(x)\exp(-i\xi\cdot x)\,dx$. Let $\nu$ spread $\mu$ uniformly in direction in the frequency plane, placing an atom of the same mass at the origin if needed. Thus $q(|x-y|)$ is the Fourier integral of $\nu$ at $x-y$. The expected dot products of $g$ have the same formula with measure $d\nu'(\xi)=J_0(|\xi|)^2\,d\nu(\xi)$, by two circle integrations.

For any smooth compactly supported cutoff $\phi$, Fubini gives
$$
 \mathbb E\sum_i |\widehat{\phi g_i}(\xi)|^2
    =\int |\widehat\phi(\xi-\eta)|^2\,d\nu'(\eta).
$$
On $R\le|\xi|<2R$ with $R=2^n$ and $n\ge1$, integrate first over this annulus. For $R/2\le|\eta|<4R$ use the square integral of the entire Fourier transform and $J_0(|\eta|)^2=O(1/R)$, by the circle decay estimate in [the transition argument](rings.md). Outside this range $|\xi-\eta|\ge R/2$, so rapid decay bounds the integral by $O_\phi(R^{-6})$. Cauchy–Schwarz in the product of the frequency annulus, label index and probability space bounds
$$
 \mathbb E\sum_i \int_{R\le|\xi|<2R} |\widehat{\phi g_i}(\xi)|\,d\xi
 \ \le\ C_\phi\left(\sqrt{R\mu([R/2,4R))}+R^{-2}\right).
$$
The right side is summable under our assumption. Low frequencies cause no problem. Hence almost surely every $\phi g_i$ has integrable Fourier transform and a continuous representative by inversion. Apply this to countably many cutoffs equal to one on successively larger disks. The representatives agree on overlaps by continuity and equality almost everywhere.

It remains to see why these continuous averages are impossible. The rest of the proof is deterministic and does not assume stationarity.

## The geometry of continuous circular averages

Fix a measurable simplex-valued function satisfying (2) with continuous representatives $g_i$ of the six circular averages. Write $H_i$ for the closed essential support of $f_i$, consisting of points in every ball about which the integral of $f_i$ is positive. These sets cover the plane and each $f_i$ vanishes almost everywhere off $H_i$. Put $S(x)=\{i:x\in H_i\}$. There can be overlap even on open regions.

The following properties hold.

* For $i\in S(x)$, $g_i(x)=0$. This follows from (2) integrated over directions and continuity.
* If $x$ and $y$ are a unit apart and $x\in\operatorname{int} H_i$, then $y\notin H_i$. Indeed integrate $Mf_i$ on a small ball $D$ about $x$ contained in $H_i$. The integral is zero but by reversal equals $\int f_i M1_D$. The latter weight is bounded below near $y$.
* At every point of $\omega_x$ the list contains some label outside $S(x)$. Otherwise on a ball $D$ about one such point we would have $\sum_{i\in S(x)} f_i=1$ almost everywhere. Thus $\sum_{i\in S(x)}g_i$ would be bounded below by a positive constant near $x$, first almost everywhere and then by continuity.
* If an open arc lies in $H_i$, no nonnormal unit neighbour of an interior point of the arc lies in $H_i$. To prove this take a compact subarc about the contact and a short arc of unit displacements about the chosen direction. The sum map from the two angular coordinates to the plane has nonsingular derivative. Restrict both intervals so it is a diffeomorphism onto its image. Translate the first arc by vectors tending to zero chosen so the actual averages agree with $g_i$ for almost every point of the translated arc. This is possible by Fubini. The integral of $f_i$ over the two angular variables tends to zero by nonnegativity and uniform continuity of $g_i$ on a compact set about the first arc. It also converges to the integral at zero shift by local $L^1$ translation continuity and the bounded density after change of variables. Thus $f_i$ vanishes almost everywhere on the interior of that image, giving the claim.

The third property implies that $|S(x)|\le4$. Six is immediately impossible. For five, the one remaining label would cover the entire circle, contradicting the fourth property at a chord of length one.

We need two further facts in order to use the argument of [binary.md](binary.md) with the $H_i$ in place of closures of open patches. In particular one must not assume that an arbitrary connected subset of $H_i$ has the full straddling property.

### Four-label points are isolated within their type

Fix a set of four labels $A$. At any $x$ with $S(x)=A$ the complementary pair $B$ meets every list on $\omega_x$. Just as in the six-position argument of [binary.md](binary.md), the angular directions with a singleton $B$ list form a dense open set. There are two nonempty open states, exchanged by $\pm k$, where $k=\pi/3$. Each state is the interior of its closure, since both states accumulate at every point of their complement. Write $W_x$ for their common boundary.

Suppose other centres $y$ with $S(y)=A$ tend to $x$. Pass to a subsequence where the directions of their displacements converge. Let $d=|y-x|$ and use the axis $y-x$ as angular origin temporarily. For small $d>0$, express
$$
 y+e(t)=x+e(\alpha_+(t))+e(\alpha_-(t)),\quad
 \alpha_\pm(t)=\arg(d+e^{it})\pm\arccos(|d+e^{it}|/2),
$$
using smooth degree-one lifts of the argument. Both maps are increasing circle diffeomorphisms since they are $C^1$-close to rotations. The two summands are nonparallel. Wherever all three singleton states are defined, the two states at $x$ are equal since both must differ from the one at $y$, by the arc exclusion property. This holds on a dense open set of angles. Regular openness makes the equality exact for the transported open states. Hence the map
$$
 F=\alpha_+\circ\alpha_-^{-1}-2k
$$
preserves both states and $W_x$, and so does conjugation of $F$ by any rotation by a multiple of $k$.

For clarity, Taylor expansion gives
$$
 \alpha_\pm(t)=t\pm k-d\sin t\mp d\cos t/\sqrt3+O(d^2),
 \qquad F(t)=t-(2d/\sqrt3)\cos(t+k)+O(d^2).
$$
The errors are uniform by smoothness near $d=0$. Among the six conjugate maps, some displaces any prescribed angle in the positive direction by at least $d/2$ and at most $2d$ for all sufficiently small $d$. Apply this at the left endpoint of a fixed nonempty component interval of one open state on $\omega_x$. For small enough $d$ this sends a boundary point into that interval, impossible. The component and endpoint are fixed in absolute coordinates, with the same length after rotating the axes. This argument is the open-state version of [OpenAI's binary-centre separation in family 158, §5](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/palettes.tex).

### Using the two-colour circle obstruction

Assume $S(x)=A$ has four elements. The third property above gives exactly the forbidden outside cover in [binary.md](binary.md). Here are the precise changes needed for the supports $H_i$.

1. The two-label fact uses only interior exclusion and arc exclusion, both proved above. A set of points with all four labels $A$ cannot be a nontrivial continuum by isolation. This replaces the open-lune argument.
2. Say a position with central pair $D$ is marked if arbitrarily small neighbourhoods contain a nontrivial compact connected set of points whose full list equals $D$. These sets are disjoint from $\omega_x$. The two-disjoint-pairs proof applies directly to the marked positions. It starts with such continua and a sequence of distinct double-list points. For the transverse intersection $v$ of circles about $s,t$ with lists $D,F$ respectively, we check all four labels directly. If $v$ lacks one member of $D$, let $i$ be the other. Near $v$ lists are contained in $F\cup\{i\}$. A short arc of $\omega_t$ through $v$ must then lie in $H_i$ by the two-label fact at $t$, since no list on it is contained in $F$. This is impossible at the nonnormal contact with $s\in H_i$. Interchanging the pairs gives all four labels. This avoids the approximation by interior points in the disjoint-patch proof. Isolation now gives the same contradiction.
3. At an unmarked position the needed arcs in the open region $P_D=\{z:S(z)\subset D\}$ have a common label throughout, in place of a singleton list everywhere. Indeed otherwise two points of the arc would have opposite singleton lists. Any two such points in the same open connected component of $P_D$ can be joined inside it by a polygonal path. If the two interiors overlap there is already a nontrivial continuum of double-list points. Otherwise, the path must encounter a point at which every small ball contains both kinds of singleton. To see this, double-list points have no interior in the component, so singletons are dense, and the two relative closures meet by connectedness. In a small ball apply the rectangle separation argument from fact 3 of [binary.md](binary.md), obtaining a forbidden continuum. Work throughout in a sufficiently small open ball about the unmarked position intersected with $P_D$.
4. The only remaining applications of straddling there are to actual circular arcs. For these the fourth property above gives the full strict straddling conclusion as well. If a distance along a circular arc has values on both sides of one, some interior contact is nonnormal, since the squared distance is a constant plus a sinusoid. The limiting directions of $H_a$ at $x$ can be used in place of directions of $U_a$. Every member of $S(x)$ has such directions, and its support cannot be confined locally to a circle by its positive area in every ball.

The available-parameter argument and the six-position contradiction therefore apply, ruling out four labels at $x$. The proof of the three elementary facts in [binary.md](binary.md) is only needed with the replacements just specified.

Finally the plane is covered by six closed sets $H_i$ with multiplicity at most three and with unit pairs excluded in each interior. Delete their finitely many topological boundaries and assign each remaining point to the least index covering it. The patches obtained are open and disjoint with dense union. Each closure lies inside its original $H_i$. This contradicts [the fourfold-point theorem](multiplicity.md).

This proves (1). The moment assertion follows from the geometric series bound on the summands when $\int t^{1+\epsilon}\,d\mu(t)<\infty$.
