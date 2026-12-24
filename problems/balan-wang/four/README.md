# Seven unit measurements in dimension four

The paper *The optimal seven real measurements for phase retrieval in dimension four* proves global optimality by comparison within each sign class. The checker provides the finite computations in that proof. Run it from the problem directory or the ancillary directory of the source archive.

```sh
python3 -B -O four/verify.py
```

Use Python 3.11 or later. Verification needs only the standard library. It does not run an optimizer, evaluate a transcendental function, or use floating point. The program regenerates 908 normalized candidate signs in the rank-three complement, checks the disjoint orbits of the 11 supplied representatives and verifies the score and uniqueness certificates in all 11 classes. Every sign in the enumeration is covered even if no realization is presumed.

* `patterns.py` generates signs, alternating relations and orbit representatives.
* `exact.py` supplies outward integer intervals at scale $10^{60}$, determinants and linear algebra.
* `equilibrium.py` constructs the polynomial equations and proves a contraction in the box of radius $10^{-40}$ about the proposed center.
* `verify.py` checks the gauges, all 35 singular value tests, the stationarity and comparison certificates, the table and the displayed directions. In particular it verifies the quadratic correction for any negative multiplier.
* `certificates/class-06.json` specifies the winning solution. Indexing is zero-based. The first 22 center coordinates specify the lower triangular gauge in row order, skipping its fixed zeros. The next is the score. These are integer approximations at the above scale. The isolated polynomial root defines the exact optimizer.

The table in the article uses fewer digits than the integer intervals. A rounded table of rows is only an illustration. Applying a checker to a different rounded matrix gives a different question.

## Repeating discovery

```sh
python3 -B four/discover.py --folder .runs/four
python3 -B -O four/verify.py --folder .runs/four
```

The optional numerical search uses NumPy and SciPy. It classifies normal starts, fits an epigraph by constrained optimization, polishes the equilibrium and searches for comparison multipliers. Rerunning with the same output directory checks finished classes first. Use `--classes 6` for the winner only. Seed 618311 and a limit of 5000 starts are defaults. An optimizer can fail or choose different representatives on another platform. The verifier is independent of those choices and expects the displayed gauge, labels and rounding of the supplied winner. A different representative can pass the class comparison without reproducing the illustration.
