# Exact certificates for finite adjacent-horizon searches

This tool encloses $\operatorname{val}(k,n)$ for any supplied $1\le k<n$ using the [rectangle formulation](../rectangle.md). It can identify a strict reversal or a strict decrease when the two exact intervals separate. An overlap leaves the pair undecided.

## Run a search

From this directory, run the following with Python 3. Discovery uses NumPy and SciPy. Replay uses the Python standard library.

~~~sh
python3 search.py discover 5 13 short.json --grid-size 20 --refinements 3 --passes 60 --tolerance 1/20000
python3 search.py discover 5 14 long.json --grid-size 20 --refinements 3 --passes 60 --tolerance 1/20000
python3 search.py compare short.json long.json
~~~

The stored examples support replay without discovery.

~~~sh
python3 search.py replay examples/k5-n13.json
python3 search.py compare examples/k5-n13.json examples/k5-n14.json
python3 search.py compare examples/k10-n30.json examples/k10-n31.json
~~~

The printed intervals round outward. Strict comparisons use the exact underlying rational bounds. Discovery may return a wider interval than requested after reaching its pass or refinement limit. Increasing grid size or refinements can reduce grid error. Increasing the number of passes can remove missing cut constraints, and increasing the integer scale can reduce rounding error.

## What the verifier proves

**Primal lower bound.** The certificate records a rational $k\times(n-k)$ matrix $x$ and a grid ending at $1$. Replay checks that the entries are in $[0,1]$, nonincreasing in the selection index and nondecreasing in the rejection index. This makes $x$ a feasible word distribution in the rectangle formulation. For each grid interval $[\ell,h]$, take a tangent $T$ to the concave function $B_n(q)=\mathbb E\min(k,\operatorname{Bin}(n,q))$ at the interval midpoint. At the first interval use the tangent at zero, which is $nq$.

At each endpoint with $T(q)>0$, the shortest-path oracle computes the smallest cut and divides it by $T(q)$. If the smaller normalized endpoint value is $c$, every comparator cut is at least $cT$ at both endpoints. Both functions are affine in $q$, so the inequality holds throughout the interval. At the omitted zero endpoint the cut is nonnegative and $T(0)=0$. Since $c\ge0$ and $T\ge B_n$, this proves the lower bound $cB_n$ on that interval. The verifier takes the smallest such $c$.

**Dual upper bound.** A probability mixture on comparator words and positive layers bounds the minimum normalized cut from above for every strategy. The weighted normalized cut is an affine function of $x$. By the rectangle construction, maximizing that function over feasible $x$ is equivalent to maximizing it over individual words, whose comparison matrices are zero-one. For a selection with $b$ previous rejections, its corresponding matrix row has $b$ leading zeroes followed by ones. The contribution of this edge is therefore the suffix sum of that row's aggregate coefficients. Rejection edges contribute zero. The longest path gives the exact maximum once the constant term is added.

**Discovery.** A finite linear program maximizes the trial ratio over $k(n-k)$ monotone variables, initially with one comparator per grid layer. After each solve, shortest paths supply violated comparator constraints. The LP multipliers provide candidate dual weights. The primal is rounded on a fixed integer scale and clamped to the neighboring order bounds. The dual weights are rounded to nonnegative rational masses of total one. Exact replay proves bounds from those witnesses regardless of solver precision. Grid intervals responsible for a wide certificate are subdivided for the next LP solve.

With $m=n-k$, each shortest-path query takes $O(km)$ arithmetic operations. For $G$ grid layers, separation in one pass takes $O(Gkm)$. A cut row has at most $n$ coefficients, and there are $O(km)$ order constraints. For $S$ nonzero dual weights, replay uses $O(Gkm+Sn)$ arithmetic operations in addition to evaluating binomial benchmarks. These are arithmetic-operation counts. Rational bit lengths and LP work also affect runtime. A cutting-plane pass can still discover many distinct constraints over a run. The tool never enumerates the word simplex.

## Representative pairs

| Capacity | Short horizon and certified interval | Long horizon and certified interval | Certified decrease |
| --- | --- | --- | --- |
| 5 | 13, $[0.934674820,0.934724866]$ | 14, $[0.932627280,0.932677492]$ | at least $0.001997328$ |
| 10 | 30, $[0.953119291,0.953194229]$ | 31, $[0.952629060,0.952708726]$ | at least $0.000410565$ |

All four certificates use the discovery options in the example commands. The two comparisons took 0.18 s and 1.13 s, respectively, in one standard-library replay on the project host. The certificate files total about 32 KB. The two pairs are strictly decreasing. Other pairs require their own certificates.
