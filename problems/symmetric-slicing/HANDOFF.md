# Where the proof stops

**1 January 2027. The proposed sharp bound is unresolved.** No counterexample to it was found. There is no estimate here that converges to the proposed constant as the dimension increases. The current lower bound misses by about 0.011765 nats per coordinate. That error grows linearly on Cartesian powers.

## The exact missing step

Write $U_K$ for the uniform law on an origin-symmetric convex body of positive volume in $\mathbb R^d$. Prove

$$
\log \frac{12^d\det\operatorname{Cov}(U_K)}{|K|^2}\le 0,
$$

or exhibit one body where the left side is positive. A uniform $o(d)$ upper bound along any unbounded sequence of dimensions would be enough. Pad Cartesian powers of any proposed exception by unit intervals. The left side adds, and the intervals cost zero. Even a sign proof by this route would need a separate argument excluding equality on other bodies.

## What has changed

- [Entropy, Theorem 6.1](same-dimension.pdf#page=14) removes nonuniform competitors in the same dimension for all sufficiently large dimensions. The minimum over bodies is left symbolic. Once the body inequality holds in every dimension, powers of any fixed nonuniform even log-concave law give strictness by the positive penalty in that theorem. The [Rényi and channel formulas](README.md#one-unknown-constant-controls-entropy-and-capacity) depend on the same missing geometric value.
- [Geometry, Theorem 1.1](cells.pdf) proves a transfer from stable second moments to a covariance determinant. The rank cutoffs 57 and 58 depend on [Laarhoven's Theorem 19](https://hexagonmath.org/pdf/2612.01886v3#page=22). The proof uses representatives of uniform classes modulo translations by a lattice. An arbitrary convex body need not tile space this way. The variation in one generator gives one additional dimension for unimodular systems. A tight section or quotient can leave the class, so the extra dimension cannot simply be iterated.
- [The variance stability proof](paper/stability.tex) singles out the cube when the variance of the matrix logarithm of the Gaussian transport derivative is maximal. The proof does not show that an entropy minimizer has maximal variance.

## What would justify reopening

A useful new argument would control a quantity that adds on products and vanishes at a cube, without a fixed positive loss per coordinate. For example, a theorem forcing near-saturation of the transport variance bound for a sequence approaching the worst normalized entropy would close the numerical gap by the stability estimate. Another route would be a substitute for the cumulative projection estimate in [the geometry paper](cells.pdf#page=2) that works without a translation tiling. Either route needs a proof on unrestricted symmetric bodies.

Three checks prevent false shortcuts. [Two exact graphs](cells.pdf#page=10) defeat monotonicity of the covariance matrix under natural changes of the graph. [The eight-dimensional example](experiments/level_average.py) defeats a direct average over uniform levels. [The Gaussian channel test](audit/noise.md) rules out a pointwise sign proof for either of two estimation formulas, even for any fixed convex combination. These are obstructions to methods. The tests do not decide the displayed inequality.

Further enumeration of low-dimensional traps would have little evidential value for the universal sign. One exact violation, a comparison removing the linear loss, or a concrete flaw in the arguments above would change that assessment.
