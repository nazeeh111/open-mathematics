# Layer matching in Lean 4

[Article](../layers.pdf) · [Replays](../README.md) · [Application](Check.lean) · [Axiom checks](../verified/lean.txt)

Fix integers $1\le k\le n<N$. Write $B_{k,n}(q)=\mathbb E\min\{k,\mathrm{Bin}(n,q)\}$. A pair of laws $F,G$ is matched if for every $t\ge0$ the values $B_{k,n}(\Pr_F(X>t))$ and $B_{k,N}(\Pr_G(X>t))$ agree. This condition implies equality of the expected sums of the $k$ largest observations. For that pair, $R_{k,n}(F)$ and $R_{k,N}(G)$ use the optimal online policy at the specified law and horizon.

[MatchComplete](../../monotonicity/lean/Prophet58/MatchComplete.lean) proves

$$
\left(\forall F,G\text{ matched},\ R_{k,N}(G)\le R_{k,n}(F)\right)
\ \Longleftrightarrow\ n=k\text{ or }(k=1\text{ and }n\mid N).
$$

All laws are nonnegative with finite positive mean. In each numerator, a separate supremum is taken over measurable online decisions with a private seed independent of the i.i.d. experiment. In every exceptional case the proof constructs two laws on the same three values with a strict reversal. In particular, every adjacent pair above capacity admits such a reversal. The [original horizon problem](../../monotonicity/) takes two infima over laws. None of these reversals contradicts the comparison of the two infima.

For each $k$ and every $0<s\le1/(12k)$, [MatchFixed](../../monotonicity/lean/Prophet58/MatchFixed.lean) also proves the fixed-law estimate in Theorem 1.2. Put $h=11ks^2/10$ and use the values $0,1,1+h$ with probabilities $s^2,s-s^2,1-s$. At every $n>k$ the ratio strictly increases, and $1-R_{k,n+1}$ is positive and at most $(10ks/9)(1-R_{k,n})$. The law stays fixed throughout this infinite sequence.

## Scope

The formal comparison is quantified over pairs with matched counts. It proves the equivalence, the existence of three-point counterexamples for every failing triple and the uniform fixed-law statement. The construction for a failing triple may choose the premium coefficient separately for that triple. Existence and uniqueness of the transformation for every input distribution, the common coefficient for sufficiently small parameters across finitely many pairs, the optimal leading asymptotic, the vanishing infimum of the regret quotient and the absolutely continuous examples are treated in the article. The two [integer certificate programs](../anc/) for explicit examples are separate checks.

## Reproduction

Run `sh verify.sh` here using Lean 4.19.0, Lake and the dependencies in the [shared manifest](../../monotonicity/lean/lake-manifest.json). The script checks all 79 imported project modules and three Lake files against [the manifest](lean.sha256). It then builds the imported modules, checks the application statements and verifies the list of axiom dependencies. The private seed may be any independent probability space. The kernel results use only propositional extensionality, classical choice and quotient soundness.

* [MatchCount](../../monotonicity/lean/Prophet58/MatchCount.lean) factors the shortfall into a power and a continuous polynomial. [MatchLaw](../../monotonicity/lean/Prophet58/MatchLaw.lean) models the ordinary three-atom probability measures.
* [MatchControl](../../monotonicity/lean/Prophet58/MatchControl.lean) gives the optimal shorter rule in the example family. [MatchEstimate](../../monotonicity/lean/Prophet58/MatchEstimate.lean) bounds the longer loss, retaining an additional decision in the divisible case.
* [MatchTheory](../../monotonicity/lean/Prophet58/MatchTheory.lean) proves strict separation of the leading coefficients, chooses the constants and handles both universal cases. [MatchPoints](../../monotonicity/lean/Prophet58/MatchPoints.lean) obtains both matching probabilities by the intermediate value theorem. [MatchRealize](../../monotonicity/lean/Prophet58/MatchRealize.lean) compares the losses at a common scale. [MatchComplete](../../monotonicity/lean/Prophet58/MatchComplete.lean) applies stochastic ordering, classifies the integer parameters and relates the rewards to the product experiment.
