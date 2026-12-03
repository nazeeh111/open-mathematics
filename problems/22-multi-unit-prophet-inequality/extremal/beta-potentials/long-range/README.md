# Exact beta-potential certificates at longer horizons

| Capacity | Adjacent horizons | Certified decrease |
| --- | --- | --- |
| 2 | 50 to 51 | at least 0.0001033403 |
| 3 | 45 to 46 | at least 0.0001393545 |

The three-selection pair is the same horizon where a perturbed, nearly worst-case law has an increasing same-law ratio. The certificates compare the optimized values.

Run the rational replayer from this directory.

~~~sh
python3 ../verify.py k2-50-51.json
python3 ../verify.py k3-45-46.json
~~~

Discovery used a damped Newton iteration for the concave beta objective, starting from normalized Bellman values of approximate witness laws. The active affine lines give the gradient by integration against the beta density. For consecutive active lines with intersection $p$ and slopes $b_i>b_j$, the contribution to the negative Hessian is $n f_\beta(p)\Delta(p)\Delta(p)^\top/(b_i-b_j)$, where $\Delta(p)$ is the difference of their coefficient vectors. The resulting potentials were rounded at scale $10^{16}$ to preserve closely spaced active lines. The replayer checks primal feasibility, integrates exactly, and bounds the exact supporting plane over the feasible polytope using the stored nonnegative multipliers. Its inequalities are independent of Newton convergence or the accuracy of the starting laws.

Run `python3 rising-law.py` alongside the three-selection certificate to check the [ordinary 43-atom example](rising-law.json). Its ratio at 45 draws is within $0.00052$ of the infimum and its own ratio rises by more than $0.000019$ at 46 draws. The fixture uses rational probabilities and bounded nonnegative rewards; the script evaluates both optimal online rewards and both prophet benchmarks using fractions.
