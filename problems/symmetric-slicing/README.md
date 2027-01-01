# Two extra points in symmetric slicing

**Can two points chosen for the area they span be easier to trap than four independent points?**

[Read the paper](two-extra-points.pdf) · [Download the experiment](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/symmetric-slicing/demo/two-points.html) · [Inspect the Lean statements](formal/README.md) · [Get the complete study](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/symmetric-slicing/two-extra-points.zip)

<img src="demo/acceptance.svg" width="326" alt="A symmetric quadrilateral in a clipped square. Both orange points lie inside the hull of the two blue points and their reflections.">

Draw four independent points in a square. Reflect the first two through the center to form the blue quadrilateral. Keep the first pair if both orange points land inside.

Each orange point contributes one factor of the shaded area fraction. The two together give exactly the **squared determinant** weighting. In the picture the trap is the dashed octagon. Cut off corners this way and the probability of trapping the accepted pair is **53.93%**, compared with **58.62%** for four independent points. [Page 3](two-extra-points.pdf#page=3) gives the calculation. Open the downloaded HTML locally to move the points and change the trap.

**The general sign remains open.** This study gives exact equivalences, results for several classes, and counterexamples to stronger statements. It is an AI-assisted research manuscript for review. The analytic arguments have not undergone external peer review.

## What the experiment measures

In dimension $d$, draw $d+2$ independent points uniformly from the centered cube of side one. The chance that both extra points hit the symmetric convex hull of the first $d$ is $1/(3^d d!)$. Conditioning on that event gives the first $d$ columns density proportional to the square of their determinant.

Let $A$ be the part of the cube inside a full-dimensional origin-symmetric convex body used as a trap. Let $U_A$ denote the uniform law there. The ratio is exact.

$$
\frac{\Pr(\text{accepted sample lies in the trap})}
{\Pr(\text{all }d+2\text{ independent points lie in the trap})}
=\frac{12^d\det\operatorname{Cov}(U_A)}{|A|^2}.
$$

The numerator uses the conditional law. The denominator uses a fresh independent sample. Every symmetric convex body can be scaled into the cube without changing the right side. Proving that this ratio never exceeds one would settle the sharp symmetric body inequality. If a single trap had ratio $r>1$, its $k$-fold Cartesian power would have ratio $r^k$ for a **single** determinant in dimension $kd$. Even an upper bound with a uniform sublinear error in the logarithm would therefore suffice.

## Where to start

| Question | Result in the manuscript | Read |
| --- | --- | --- |
| How far is the general entropy bound from the cube? | After whitening, at least $1.23068853$ nats per coordinate. The proposed sharp value is $\frac12\log 12\approx1.24245332$. | [Transport proof](two-extra-points.pdf#page=43) · [Rational certificate](experiments/transport_fourth.py) |
| How much entropy can a nonuniform law save over the best body in the same dimension? | At most $C_\epsilon d^{-2+\epsilon}$ total nats for every $\epsilon>0$. The saving is zero near any uniform symmetric convex body. | [Neighborhood theorem](two-extra-points.pdf#page=99) · [All scales](two-extra-points.pdf#page=103) |
| How many extra dimensions are needed to pass from bodies to densities? | One suffices for all sufficiently large dimensions. The error bound measures how much the information in one observation fluctuates. The proof uses the $5.49$ variance bound and gives no explicit threshold. | [Interval mixture](two-extra-points.pdf#page=82) · [Checked identity](formal/Mixture.lean) |
| What happens when only the radius matters? | At fixed covariance the exact Rényi minimizer switches once from a uniform ball to a radial exponential. The proof works in every dimension and extends to proportional level covariances. | [Radial theorem](two-extra-points.pdf#page=18) · [Derivative check](formal/Profile.lean) |
| What if dependence comes from mixing independent signals? | For surjective linear images of independent symmetric log-concave variables the cube bound holds. After whitening, both total variation and $W_2$ distance to a rotated isotropic cube are bounded linearly by the small **total** entropy gap. | [Stability](two-extra-points.pdf#page=36) · [Rényi orders](two-extra-points.pdf#page=40) |
| What if the noise is uniform on a projected cube? | At fixed projection codimension $k\ge1$, all dimensions reduce to dimensions below $24k$, including equality. This uses the quadratic variance bound in [Goel, Theorem 1.1](https://hexagonmath.org/pdf/2612.10076v1#page=2). | [Finite reduction](two-extra-points.pdf#page=77) · [Scalar proof](formal/Surplus.lean) |
| What if a box changes its shape and position with height? | The sharp inequality holds through order $13/12$ when no individual log width accounts for more than $1/24$ of the rate of log volume loss. The centers can move as far as convexity permits. | [Moving sections](two-extra-points.pdf#page=90) · [Exact integrations](experiments/axis.py) |
| Which noise maximizes capacity at a fixed power? | For linear images of independent symmetric log-concave noise and whitened power $s\ge4$, a rotated cube is optimal. The advantage over Gaussian noise approaches 0.2546 bits per coordinate. | [Channel model](two-extra-points.pdf#page=42) · [Finite power](two-extra-points.pdf#page=95) · [Certificate](experiments/capacity.py) |

A uniform sample from the source cube gives more probability to image points with larger fibers, meaning larger sets of points that map there. A uniform sample from the projected body gives equal weight per unit volume. The two projection rows address different laws.

## From densities to bodies in the same dimension

Let $b_d$ be the minimum Shannon entropy after whitening among uniform laws on symmetric convex bodies in dimension $d$. The [local proof](paper/localbody.tex) and the [contraction argument](paper/rayflow.tex) separates two questions. How close can an arbitrary even log-concave density get to $b_d$? What is the value of $b_d$ itself?

- **Near uniform laws**, there is an absolute total variation radius, independent of dimension and of the shape of the body, within which every nonuniform law has entropy strictly greater than $b_d$.
- **In high dimensions**, for any fixed $0<\epsilon<1$, the minimum Rényi entropy after whitening equals $b_d$ throughout $0\le p\le1-d^{-2+\epsilon}$. The only minimizers are uniform laws on geometrically minimizing bodies. At Shannon order the error bound above still permits a small improvement.
- The exact value conjectured for $b_d$ is $d\log(12)/2$. Multiplication of trapping ratios would amplify a single violation. Applying the same argument to the error between two minima would require an additional inequality relating $b_{kd}$ to $k b_d$.

## The same power, different noise

For a concrete example, rotate a square by 45 degrees. A uniform noise sample in this diamond has dependent coordinates even though its covariance is the identity after scaling. With an average power budget of four per coordinate the channel already comes within $7.19\times10^{-8}$ nats per coordinate of the limiting gain over Gaussian noise.

[<img src="demo/capacity.svg" width="760" alt="The remaining gap to the limiting capacity gain at power four is about 7.18 times ten to the minus eight nats per coordinate. From power four onwards the diamond is optimal in the comparison class.">](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/symmetric-slicing/demo/capacity.html)

[Download the capacity calculator](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/symmetric-slicing/demo/capacity.html) and open it locally. Change the power, switch between bits and nats, or see the gain directly. Each step down on the gap plot is a factor of 1,000.

The [finite-power proof](paper/finitepower.tex) uses [Zhang’s exact scalar capacity formula](https://arxiv.org/abs/2607.14352). The key observation is that adding uniform noise makes the output uniform modulo one interval length. When independent variables are mixed, each original direction supplies one approximate version of that test. A bound on the total error gives the sharp maximum and a stability estimate simultaneously in all dimensions within this class.

## One unknown constant

Write $H(f)=h(f)-\tfrac12\log\det\operatorname{Cov}(f)$, the Shannon entropy after changing coordinates so the covariance is the identity. Let $b_*$ be the infimum of $H(U_K)/d$ over symmetric convex bodies in all positive dimensions.

- For even log-concave densities the sharp lower **Rényi entropy after whitening per coordinate** is $b_*$ through order one. For order $p>1$ it is $b_*-1+\log(p)/(p-1)$, with limit $b_*-1$ at infinity. The [proof](two-extra-points.pdf#page=15) also gives two finite-dimensional comparison values with an error tending to zero in total nats, uniformly in the order.
- Over even log-concave additive noise laws, all dimensions and all powers under the whitened power constraint in the paper, the supremum of the **capacity gain** is $\tfrac12\log(2\pi e)-b_*$ nats per coordinate. Current bounds in the paper place it between about 0.2546 and 0.2716 bits. Dependence gives no uniform positive lower bound on the gain. Every non-Gaussian noise law in this class gives strictly positive gain at every positive power.
- The missing step is $b_*=\tfrac12\log12$. Even a proof of that equality would leave geometric rigidity to be established. [What remains to prove](paper/outlook.tex) · [Literature and formalization audit](audit/sources.md).

## Two ways to reveal hidden information

The two orange points above reveal whether both landed inside the hull of the original sample. A continuous observation can instead record the height of an interval built over a point. [Section 20](paper/mixture.tex) averages extensions of different slopes. Every point recovers its original weight after averaging, even in the tails. This makes the first-order covariance change vanish. The remaining term has a strict sign for every nonuniform law.

[Section 21](paper/temperatures.tex) attaches a separate height to each term in a convex energy. The terms can all depend on the same coordinates. Their simultaneous change in relative entropy is bounded by the cost of changing the rates of independent gamma variables. The proof gives the shape of each gamma variable from the original law. [An exact test](experiments/temperature.py) includes a two-dimensional obstruction to extending the variance estimate to arbitrary observables.

## Try to break it

Four extra witnesses would replace the square by a fourth power. This seemingly small change reverses the comparison for an octahedron inside a three-dimensional cube. Reproduce the two ratios using only Python 3.10 or newer.

~~~sh
python3 -B experiments/powers.py
~~~

The squared-determinant ratio is $243/250<1$. The fourth-power ratio is $50301/50078>1$. Two other failed proof strategies have [exact slab calculations](experiments/strips.py) and a [certified eight-dimensional counterexample to averaging level entropies](experiments/level_average.py).

## Reproduce the study

Run these commands in the directory containing this README. The [standalone archive](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/symmetric-slicing/two-extra-points.zip) avoids downloading the other investigations in Open Mathematics.

~~~sh
python3 -B experiments/check.py
~~~

This runs the standard-library certificates, a reduced zonotope enumeration and a check of the Lean source hashes. Add **--full** for the full 72 families with 456,292 coefficients. Use a Python environment with NumPy and SciPy for **--numerical**. Add **--demo** with Node installed to exercise both offline HTML experiments. The numerical runs used NumPy 2.5.5 and SciPy 1.18.1. The controller check used Node 24.14.0. [Methods and error bounds](audit/experiments.md) · [Recorded outputs](evidence/).

For an independent **Lean 4** replay, use the pinned toolchain and dependencies. The output directory must be new.

~~~sh
cd formal
lake exe cache get
python3 -B replay.py --keep-build ../lean-checked
~~~

All 15 modules compiled with warnings treated as errors in the [recorded run](evidence/lean.txt). The 95 axiom reports use only the standard axioms. The verifier must reject a deliberately incorrect normalization. [Read the statement audit](formal/README.md) before interpreting the result. The verified parts include the two-point conditioning law, comparison equivalences, product amplification, the one-coordinate averaging identity, the integral comparison for changing widths and specified scalar steps. The general sign, the analytic inputs to the differential comparisons and the full research manuscript are outside this formal verification.

The [paper source](paper/main.tex) uses pdfLaTeX with TikZ, AMS packages, mathtools, microtype, fancyhdr, booktabs and hyperref. From the study directory run

~~~sh
cd paper
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error main.tex
done
~~~

[Proof review record](audit/reviews.md) · [Source audit](audit/sources.md) · [Return to Open Mathematics](https://github.com/nazeeh111/open-mathematics)
