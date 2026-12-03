# A sharp threshold for the transitive-module tuple test

Let a forward chain of m vertices form a module M of a strong tournament. Write A for exterior vertices beating M, S for exterior vertices beaten by M, and t for the maximum matching size in the arcs from S to A. Let m_t be the first m such that the ordered counts of disjoint nonempty paths in the chain satisfy h₀≤h₁≤⋯≤h_t. Then

$$m_t=2(\log 2)t+O(1).$$

The finite thresholds at t=1,…,5 are 1,3,4,6,7. They are sharp for the tuple inequalities; the reversal criterion is sufficient. At every m≥m_t, all arcs from S to A can be reversed in some order with strict total-cycle descent at each step. Indeed the [module injection](module-matching.md) supplies one such arc while the set is nonempty (its proof uses only the path-tuple inequalities and the nonempty arc set). Flipping it preserves the module and only removes that edge from the exceptional bipartite graph, so the matching number never increases. When that graph is empty the module lies on no external cycle.

## Threshold calculation

A path in a forward chain is uniquely specified by its vertex set. Assign each vertex to one of j required path boxes or one optional unused box. With h_m(j) the resulting count, h_m(0)=1 and
$$h_{m+1}(j)=(j+1)h_m(j)+j h_m(j-1).$$
The last vertex either joins a box without creating a new path or creates a singleton path. The initial row at m=0 is zero beyond its zeroth entry. If a row increases weakly through t, so does the next: for 2≤j≤t the new jth count is at least (2j+1)h_m(j−1), whereas its predecessor is at most (2j−1)h_m(j−1). At j=1 the comparison follows directly. The [integer recurrence](transitive-run-threshold.py) therefore computes the first sufficient size exactly. Its selected entries are checked against inclusion-exclusion. [Threshold table](transitive-run-threshold.txt)

Set P_m(x)=Σ_j h_m(j)x^j. Then P₀=1 and P_(m+1)=(1+x)(xP_m)′. Every root of P_m is real and lies in [−1,0): apply Rolle's theorem with multiplicities to xP_m and use the positive constant coefficient. Thus P_m(x)/P_m(1) is the probability generating polynomial of a sum of m independent Bernoulli variables (a root −r gives success probability 1/(1+r)). The coefficients are log-concave by Newton's inequalities, so the largest index through which the row is weakly increasing is its rightmost mode. Darroch's theorem puts every mode within one of the mean. [Darroch, On the Distribution of the Number of Successes in Independent Trials](https://doi.org/10.1214/aoms/1177703287)

The mean is P'_m(1)/P_m(1)=P_(m+1)(1)/(2P_m(1))−1. The exponential generating function at x=1 is e^z/(2−e^z): the unused box contributes e^z and each of the ordered nonempty boxes contributes e^z−1. Its unique nearest pole is at ρ=log 2 with principal part 1/(ρ−z). After subtracting this term the function is analytic on a closed disk of radius greater than ρ. Cauchy's coefficient estimate gives P_m(1)=m!ρ^(−m−1)(1+O(θ^m)) for an absolute θ<1. The mean is consequently (m+1)/(2ρ)−1+o(1). The rightmost mode is m/(2ρ)+O(1), and inversion using persistence of the row inequalities proves the threshold formula.

## Restrictions on a counterexample

Since 2t≤n−m, in a sequence of strong counterexamples the limiting upper bound for the fraction in a transitive module is log(2)/(1+log(2)), about 0.4094. More precisely m≤n log(2)/(1+log(2))+O(1), by the threshold formula and the contrapositive. The previous [arbitrary-module bound](module-short-paths.md) still applies to modules with internal cycles.

Now suppose deleting b vertices X leaves a chain. At each chain position record the subset of X it beats. A consecutive run of equal subsets is a transitive module. In the matching across that module, every edge from S to A touches X: an ordinary vertex of S lies after the run and loses to every ordinary member of A, which lies before it. Thus t≤b, and any run of length at least m_b guarantees descent in a strong tournament. Each edge selected while clearing its exceptional bipartite graph touches X, preserving the transitive remainder. In particular a strong counterexample with five deleted vertices would have every constant run of length at most six. If there are r changes of subset along the chain, it must satisfy n≤b+(r+1)(m_b−1). A consecutive strict increase by inclusion independently gives a shortcut-free arc with a return triangle. These restrictions still permit many changes of incomparable subsets.

[ChainThreshold.lean](lean/ChainThreshold.lean) verifies persistence of the integer recurrence, increase through t=5 at every size from seven onward, and failure at size six. Checked with Lean 4.19.0 without placeholders or problem-specific axioms. The path interpretation, asymptotic threshold and application to reversals remain written proofs.
