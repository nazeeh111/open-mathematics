# Elliptic designs

The proof in `elliptic.tex` uses two equally spaced grids on a rectangular elliptic curve. The number of sites on each circle is a separate parameter. Sections 2–5 use equal counts and a Sobolev norm on the interpolation space. Sections 6–7 allow unequal counts and give an exactly tight design. The rational certificates cover the continuum of aspect ratios and proportions. These are guarantees within this family.

Run the following commands from the problem directory, or from the ancillary directory in the source archive.

```sh
python3 -B -O elliptic/rate.py
python3 -B -O elliptic/split.py
python3 -B -O elliptic/finite.py certificates/elliptic/grid-*.json
python3 -B -O elliptic/check_tight.py certificates/elliptic/tight-*.json
python3 -B -O design/independent.py certificates/elliptic/grid-*.json
```

Only the standard library is needed for these checks. The last command is a slower, independently written column Gramian check of the stored integer directions. The transfer from those directions to the analytic Sobolev frame uses `finite.py`. The two checkers for the analytic frames use shared interval primitives. Optimized Python removes assertions, so all checks use explicit exceptions.

## Generating examples

Use NumPy and SciPy for proposal generation. Use a new output directory for the certificate searches. Existing files are checked before reuse.

```sh
python3 -B elliptic/frames.py 8 --unit
python3 -B elliptic/frames.py 8 --mode test
python3 -B elliptic/frames.py 256 --mode bounds
python3 -B elliptic/propose.py .runs/grids 2 3 4 5 6 7 8 9 10
python3 -B elliptic/make_tight.py 10
python3 -B elliptic/make_tight.py 3 5 8 10 11 --certify .runs/grids
```

The two matrix commands print floating-point CSV. `frames.py` scales the largest row length to one by default. Pass `--unit` for the unit-row Sobolev design, or `--parseval` to whiten the whole grid before deletion and final scaling. The test mode compares log absolute minors to the kernel formula up to an additive constant over the entire grid. It retries inconclusive double precision with 45-place integer approximations. Bounds mode estimates a range for the maximum log exchange ratio divided by the dimension before deletion. It sorts the point contributions for each displacement and allows the full range of the last theta factor. These diagnostics use floating point.

`make_tight.py` uses the rational aspect and target proportion from Section 6, keeps $2m-1$ of $2m$ nodes, and solves the diagonal balancing problem by Newton iterations and QR. The first unequal split occurs at $m=10$. When exported to finite precision, even matrices from a full-spark family can lose rank. The generator checks for some such failures. A claim about an exported array needs a separate certificate.

## Exact finite enclosures

In `rate.py` an interval $[a,b]$ denotes $[a/D,b/D]$ for $D=10^{55}$. Endpoints are integers and every division is outward. The analytic error estimates for the exponent calculations are in Sections 5 and 7. `tangents.txt` gives only test arguments. Each line supplies the proportion parameter, the aspect at which to take the two tangents, and a feasible second cutoff. The signs, ordering, endpoint coverage and quadratic coefficients are checked anew.

The residue series on circle $h$ has frequencies $m(k+\alpha+h/2)$ after removing the row phase. Reduce $\alpha+h/2$ modulo one to $\gamma\in[-1/2,1/2]$. All arguments of the complex exponentials are rational multiples of $\pi$. The code reduces them to a quadrant before applying the certified Taylor polynomials. The real exponential with exponent $-\pi v$ for $v\ge60$ lies in $[0,1/D]$. For smaller $v$ the code repeatedly halves the argument and squares the result. Integer square roots bound the scaled square roots in the normalizations.

For the equal grids, `finite.py` multiplies each column by its reciprocal dominant Gaussian factor before normalizing. For $|k|\ge25$ the scaled exponent in magnitude is at least $0.3|k|(|k|-1)$ since $mt\ge1/10$. The two half tails begin below $e^{-180}$ and have successive ratios at most $e^{-15}$. In the energy sum a second Gaussian factor absorbs $1+4\pi^2m(k+\gamma)^2$ for $m\le128$. The error allowance $1/D$ covers each omitted tail sum. The code encloses both the analytic unit rows and the unit directions represented by the integers. If the largest possible entry difference is $\epsilon$, every square block differs by at most $m\epsilon$ in Frobenius norm. That is also an upper bound on the change of any singular value. The program expands the independently usable integer bracket by that amount.

## Exact tightening

The tight records contain row multipliers, a proposed bracket and an upper witness. The verifier reconstructs the analytic matrix $X$ directly. Multiplying the second circle by $\exp(-\pi m t s/4)$, removing the dominant Gaussian factor from each column and omitting the constant normalizations of the columns preserve the balanced frame up to orthogonal transformations. This follows because the balanced column space is unique up to common scaling of the diagonal weights, and orthonormal bases of the same space differ by an orthogonal transformation. Here $s=\lfloor 0.10949385 m\rfloor/m$. For $|k|\ge13$ the scaled Gaussian tail is bounded using the exponent $-4|k|(|k|-1)$. The entries in `weights` are divided by $10^{14}$ and used as an initial positive row scaling.

Compute $P=X(X^\top X)^{-1}X^\top$ after this scaling, by interval elimination with pivots bounded away from zero. Put $M=10^{19}$ and require a symmetric integer matrix $C$ with entrywise error between $C/M$ and $P$ at most $1/M$. On any $m$-subset the spectral error is at most $m/M$.

The argument for the balancing test is as follows. With $n=2m-1$ use diagonal factors $\exp(z_i/2)$ and the log determinant potential of Section 6, restricted to the sum-zero hyperplane. In these coordinates its gradient in the hyperplane at zero is $\operatorname{diag}P-(m/n)\mathbf 1$. Its Hessian is $\operatorname{Diag}(\operatorname{diag}P)-(P_{ij}^2)_{ij}$ by differentiation. Using $C/M$ costs at most $1/M$ in each gradient entry and $4/M$ in each Hessian entry since $|P_{ij}|\le1$. Test that the gradient norm, bounded by $n$ times the maximum entry magnitude including the error, is below $r(1-2mr)/K$, with $r=10^{-9}$ and $K=256$. Test that the Hessian exceeds $1/K$ on that hyperplane by subtracting $4n/M$ times the identity from the approximation and adding the orthogonal projection onto constants.

On the ball $\|z\|_2\le r$, each probability proportional to a squared minor times $\exp(\sum_{i\in B}z_i)$ is at least $e^{-2mr}\ge1-2mr$ times its value at zero. For every direction the Hessian is the variance of the corresponding subset sum. Minimizing the second moment about an arbitrary constant transfers this same lower bound to variances. Integrating radially, the gradient points strictly outward on the boundary. The exact minimum is inside. Comparing the scaled column Gram matrices by positive semidefinite order, then applying the diagonal row scalings on a principal block, bounds the new least squared singular values by factors between $1-2r$ and $1/(1-2r)$ of their values at zero.

For a proposed score interval $(l,u]$ the verifier therefore tests positive definiteness for every $m$-block of

$$
 (1-2r)(n/m)(C/M-(m/M)I)-l^2 I.
$$

On the upper witness it requires failure of positive definiteness of

$$
 \frac{n}{m(1-2r)}(C/M+(m/M)I)-u^2 I.
$$

Both tests clear all denominators. The interval calculation proves a bound for the exactly balanced analytic design. Rounding the Newton iterate itself does not preserve exact tightness.
