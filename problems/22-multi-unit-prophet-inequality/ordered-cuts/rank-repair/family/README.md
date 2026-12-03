# A common rejection-rank rule at four adjacent pairs

For two slots and each long horizon \(N=8,9,10,11\), sample a decision word from any optimal full quantile flow. Independently choose one rejection rank to delete. Give the second rejection weight \(3/2\) and every other rejection weight one, then normalize the weights over the \(N-2\) ranks.

For every such optimal long flow, the shorter projected flow has full quantile coverage ratio at least \(1/2500\) above \(\operatorname{val}(2,N)\). The exact tested lower ratios are

| Long horizon \(N\) | Projected ratio lower bound |
| ---: | ---: |
| 8 | \(0.8715\) |
| 9 | \(0.8678\) |
| 10 | \(0.8647\) |
| 11 | \(0.86217\) |

The replay independently bounds each nine- or neighboring-draw optimum via the [beta potential](../../../extremal/beta-potentials/README.md). As in the [nine-draw certificate](../README.md), nonnegative combinations of long ordered cuts enclose the race coordinates of every optimal flow, with a residual bound valid on the full unit cube. The coordinate intervals are rounded outward on the \(10^{-9}\) grid. The projection is an affine interpolation of neighboring long race coordinates, using cumulative deletion probabilities. The verifier turns the projected boxes into lower visit and selection masses, and checks the affine lower envelope of their full coverage against each claimed ratio on the entire unit interval.

The earlier rule that doubles the second rejection's weight succeeds at \(N=9\), but it is not a common repair. Upper bounds on the projected coverage from the same boxes certify that it falls below the long ratio at \(N=8,q=1/4\) and \(N=11,q=4/25\), for every optimal long input there.

Run the exact rational replay with

    python3 verify.py

The result concerns these four horizon pairs. It does not assert a common profile for other horizons or capacities.
