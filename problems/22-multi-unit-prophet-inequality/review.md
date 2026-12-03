# Expert review packet

**Question for review.** Does the exhibited three-draw policy guarantee 583/625 against the top-two prophet for every integrable nonnegative law, and does the five-atom four-draw law keep every adaptive policy below 0.908156 of that prophet? Check the quantifiers before interpreting the comparison.

1. Read the [model and minimax derivation](characterization.md). Check the treatment of ties in the descending quantile representation, and the reverse inequality using finite-subfamily separation.
2. Reconstruct the [three-draw policy](lower.md). The manuscript checks the two interior cubic minima analytically. The Python verifier uses exact Bernstein coefficients on a partition covering the entire interval.
3. Recompute the four-draw optimum from the [finite law](upper.md). The prophet can be obtained either by sorting each of the 625 ordered samples or by summing capped binomial counts across the four positive support gaps. Check that the rare atom has positive finite mass and value.
4. From this directory run the commands below. Standard Python 3 and Lean 4.19.0 suffice. The two Lean files import only the shipped distribution. The displayed declarations use kernel reduction and report no axioms. The lower file proves all 384 scaled coefficient inequalities. The upper file checks normalization, positive denominator, both exact scaled numerators and the comparison to 91/100. The sharper comparison follows by integer cross multiplication from the exact numerators and is checked in Python. The probability model, optimality argument, layer integration, real polynomial positivity from the Bernstein signs, and their connection to the formal computations are written arguments.

~~~sh
python3 lower.py
python3 upper.py
lean Lower.lean
lean Upper.lean
~~~

An independent AI reviewer reconstructed the lower guarantee via the analytic cubic minima, recomputed the upper ratio using stop-loss updates and binomial layers, and compiled the Lean sources. The reviewer flagged broken Markdown in the upper recurrence; the expression was corrected. External review is outstanding. Searches stopped at the preregistered one-pair ceiling. The certificates supply no map from optimal flows at one arbitrary horizon to feasible flows at its predecessor.
