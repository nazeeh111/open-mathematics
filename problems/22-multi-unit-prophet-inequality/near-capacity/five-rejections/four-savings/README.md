# Four-selection Poisson additive upper bound

For a Poisson stream of total intensity λ on a unit time interval, with iid rewards in [0,1], the expected sum of the largest four rewards exceeds the optimal online payoff by less than 0.286. The bound holds for every finite λ and every reward law, including laws with atoms.

Attach independent tie breakers to get a uniform upper-tail rank for each reward. Equivalently, write the stream in time and rank-intensity coordinates (t,u), where the Poisson rate is one per unit area and 0 ≤ u ≤ λ. A reward level whose strict upper-tail intensity is z occupies the region u < z, up to null sets. The offline contribution at that layer is
`B(z) = 4 − (4 + 3z + z² + z³/6) exp(−z)`.

Start with four slots and divide time into eight equal phases. The rational table `RATES` in [verify.py](verify.py) gives the maximum acceptable rank intensity by phase and remaining slots. For computing the policy, one may always use the strip 0 ≤ u ≤ 15 and generate independent zero-reward dummy points above λ if λ < 15. A selection of a dummy point spends a slot and adds no reward. The checker computes lower bounds w on the expected times spent at each positive slot count within each phase. A phase with threshold a contributes at least `w min(a,z)` to the expected online contribution at layer z, by integrating the selection rate on the intersection 0 ≤ u < z and 0 ≤ u ≤ a.

For each phase the strip generates a Poisson count of mean 15/8. Conditional on this count, the rank sequence is iid uniform on the strip. The checker propagates the remaining-slot distribution through these ranks with acceptance probability a/15, then averages the terminal distribution and the expected number of visits to each slot count just before an arrival. Dividing the latter by 15 gives expected occupation time by the Poisson intensity identity. All propagation uses nonnegative weights. Truncating the count sum, replacing its exponential factor by an odd Taylor lower bound and rounding times and terminal probabilities down therefore preserves the lower bounds.

The lower coverage function C(z) is the sum of the terms `w min(a,z)` and is concave. The second derivative of B is `−exp(−z) z³/6 ≥ −1`. On each grid cell of width h = 1/50, these two facts bound B − C above by the linear interpolation of its endpoint gaps plus h²/8. The checker evaluates rational upper bounds for B at these endpoints by odd Taylor truncation. For z ≥ 15 coverage is constant and B(z) ≤ 4. The resulting uniform layer gap is at most 0.285852. Integrating over the unit reward range proves the claimed additive bound.

Run `python3 verify.py` in this directory. The verifier uses only the Python standard library and exact rational arithmetic.
