# What XOR padding costs a uniform-distribution decision-tree learner

**Partial result for problem 23, 2 December 2026.** Nazeeh Abdul-Hadi specified the uniform membership-query problem, the admissible output and the comparison to coding-theoretic hardness. Codex derived the bounds and implemented the checks. The unrestricted polynomial-time learner and an applicable computational hardness reduction remain open.

Let f be any Boolean function on n original bits. Let g be a known Boolean function on m≥1 bits. Add r disjoint, independent blocks and take the XOR of f and the r copies of g, obtaining F. All errors below are uniform. A query to F costs one query to f and r evaluations of g. If f and g have trees with s and b leaves, F has a tree with at most s b^r leaves by sequential evaluation. For fixed g and r=O(log(s+1)), this is a polynomial-size, efficiently simulated transformation of every instance.

## A quantity that multiplies exactly

Use sign labels ±1 and fix 0<z<1. At a leaf of a decision tree let μ be the conditional mean of the target on that leaf. Define V_z(f) as the maximum, over ordinary trees, of E[z^D |μ|], where D is the number of queries on a uniform input. Repeated tests on a path can be suppressed. There are finitely many reduced trees. Stopping at the root gives |E f|. Splitting at i gives z times the average of the two child optima. Thus the maximum of these options computes V exactly. The exponential-time truth-table recurrence is used as a finite reference calculation.

**Tensor identity.** For disjoint inputs, V_z(fg)=V_z(f)V_z(g), where multiplication of signs is XOR in bit notation. Sequential evaluation of maximizing trees gives the lower bound: depths add, conditional biases multiply, and the two inputs are independent. For the upper bound induct on the number of free bits. Stopping gives |E f||E g|. Splitting inside f gives at most z(V_z(f₀)+V_z(f₁))V_z(g)/2 by induction, at most V_z(f)V_z(g) by the recurrence. Splits inside g satisfy the same inequality. The base case is constant. This proof permits arbitrary interleaving of the bits of different factors.

## A decoder with a leaf-count guarantee

Let H have L leaves and error e on F. Choose a nonnegative integer threshold h. There is a random restriction and pruning procedure returning a tree K on the original coordinates with

    E[leaves(K)] ≤ 1 + L 2^(−h),
    E[err_f(K)] ≤ 2^m e + min(1, z^(−h) V_z(g)^r).

Suppress repeated tests first. Mark a leaf if its path fixes the value of g in every block and queries at least h distinct gadget bits in total. Fix all gadget inputs to fresh uniform values. Keep compatible marked leaves, correcting their labels by the known XOR of the gadget values. Delete empty subtrees and contract unary nodes to their surviving child. If none survives, return a constant. A retained leaf's prediction agrees with the restricted H, after label correction, throughout its original cell; the pruning extends that label to some discarded inputs. The number of output leaves is at most one plus the number retained. Each marked leaf survives the restriction with probability at most 2^(−h), proving the size bound. For an explicit table for g, scanning the tree with its path restrictions and checking whether each restricted table is constant takes time polynomial in L,n,r and 2^m.

At a leaf with any unresolved block, that block's smaller conditional label probability is at least 2^(−m). Independence within the leaf implies the total XOR's smaller label probability is at least as large. Thus the mass of unresolved leaves is at most 2^m times the error on them. To bound shallow leaves that resolve all blocks, condition instead on any complete original input x and view H as a gadget-only tree. At a fully resolved gadget leaf the absolute bias of the gadget product is one, so each such leaf of gadget depth below h contributes at least its mass times z^h to the discounted score. The tensor identity bounds this score by V_z(g)^r. Averaging over x gives the displayed tail. On the marked mass only the original errors remain. These three disjoint contributions prove the error bound. Markov's inequality applied to both estimates with multiplier three gives both tripled bounds simultaneously with probability at least 1/3.

Even the simpler decoder which keeps all leaves has E[err_f(K)]=e and at most L leaves. Hence a polynomial-time weakly proper learner for all such padded instances would solve the unrestricted problem: call it to error ε/8, randomly restrict, and repeat independently. In one trial the probability of error at most ε/2 is at least (2/3)(3/4)=1/2. Four trials and fresh uniform validation with estimation error ε/4 simultaneously except with probability 1/16 give success above 2/3. Neither the size transfer nor this equivalence provides a hard source distribution.

## Sharp exponential rate of the padding cost

Fix g and a constant error 0<e<1/2. Write A(g) for the minimum expected number of queries of an exact tree on one uniform block. Let L_r be the smallest leaf count of an e-accurate tree for the XOR of r blocks. Then

    lim_{r→∞} log₂(L_r)/r = A(g).

For the upper bound evaluate r independent copies of a tree attaining A(g), halting with an arbitrary label after ceil(r A(g)+m sqrt(r ln(1/e)/2)) queries. The depths of the untruncated copies are independent in [0,m]. Hoeffding bounds the truncated mass by e, and a depth-h tree has at most 2^h leaves.

For the lower bound let a=1−2e. On the leaves of a minimizing tree, E|μ|≥a by correlation. Its depth exceeds h=ceil(log₂(2L_r/a)) on mass at most L_r 2^(−h)≤a/2. Consequently V_z(g)^r≥z^h a/2. Taking logarithms, dividing by r and using ln z<0 gives liminf log₂(L_r)/r ≥ ln V_z(g)/ln z for every fixed z in (0,1) with V_z(g)>0.

As z tends to 1 from below, each reduced tree has a polynomial score in z. A tree having any nonmonochromatic leaf has score strictly below 1 at z=1. Finiteness eliminates all such trees in a sufficiently small neighborhood of 1. For each remaining tree, the polynomial is E[z^D]=1−(1−z)E[D]+O_g((1−z)^2). Taking the finite maximum gives V_z(g)=1−(1−z)A(g)+O_g((1−z)^2), yielding the matching lower bound. This limit fixes g before sending r to infinity. It implies no uniform convergence rate for growing m.

For g equal to majority on three bits, at least two queries are necessary. Distinct first and second bits disagree with probability 1/2, forcing a third. The evaluator that stops after two equal bits attains A=5/2. Its XOR power therefore costs 2^((5/2+o(1))r) leaves at *every fixed positive error below one half*. For an explicit finite-r decoder, mark fully forced leaves with at least 2r+k gadget queries. At most 4e of the input mass is unresolved. In chronological order of second queries to fresh triples, disagreement with their first bits is a fresh fair bit conditional on the past. After the tree stops, complete first and second queries until every triple has two revealed bits. The disagreement count is Bin(r,1/2). A forced path needed a third query for every disagreement. Thus the decoder's error estimate improves to 4e+Pr[Bin(r,1/2)<k] and its size estimate is 1+L·2^(−2r−k).

## What a hardness reduction would still have to supply

For a circuit C in sign notation and any L-leaf predictor of its r-fold XOR, the same truncation argument bounds its correlation by

    L 2^(−h) + z^(−h) V_z(C)^r

for every integer h≥0. The deep leaves have mass at most the first term and the absolute bias on the shallow leaves contributes at most the second. A circuit with an exact s-leaf tree gives a YES instance with at most s^r leaves. Thus the formula provides a numerical soundness test for a proposed NO case, after allowing the learner its entire polynomial output-size bound L. The circuit simulates queries on all inputs. Using this route for computational hardness would require a reduction from an independently hard problem that satisfies both promises and keeps the running time below the source hardness threshold. The limit for a fixed gadget does not supply such a reduction for a growing family of circuits.

## Testing repeated explanations at the same input

For the majority gadget, every inclusion-minimal anchored subcube with conditional error strictly below 1/4 fixes all r majority values. Here minimality means inclusion-minimal *at the specified error tolerance*. Indeed an unresolved triple has absolute conditional sign bias at most 1/2, and biases multiply. Whenever the anchor triple has a unique minority, forcing its majority requires the two majority literals. Adding the minority literal leaves the target label distribution unchanged on the cube, so minimality excludes it. These statements hold for arbitrary f. The strict cutoff matters: one majority bit in a single triple can attain error exactly 1/4.

Even a union of arbitrarily many such hints at the same anchor omits every unique minority coordinate. If it is augmented by at most b arbitrary coordinates, any tree H of uniform error e has its entire path covered with probability at most

    2e + Pr[Bin(r,1/4) ≤ b].

Leaves skipping a whole gadget have error 1/2. On the other leaves the first queried coordinate in each gadget is its unique minority with probability 1/4. For this count, expose the full triple to the analysis on the first visit and complete unvisited triples after stopping. At each new visit the triple is independent of everything exposed, giving independent indicators. Compatibility on paths visiting all blocks requires the b extra coordinates to cover all those first-query minorities. The bound concerns repeated minimal explanations; adding all 3r gadget bits costs only O(log s) in the reduction above. This is precisely where a general lower bound on weakly proper learning would need a different argument.

The [COLT open problem](https://arxiv.org/html/2206.14431) asks for a computational bound. Relevant query-complexity results include [Drucker's direct-product and XOR theorems](https://arxiv.org/abs/1005.0644), the [strong XOR lemma for randomized queries](https://arxiv.org/abs/2007.05580), and [direct sums for distributional queries](https://arxiv.org/abs/2405.16340). [Koch, Strassle and Tan](https://arxiv.org/html/2407.01402v1) use a decision-tree XOR lemma in a learning hardness reduction with a constructed distribution. Its soundness under that distribution does not certify the uniform-cube inequality required here. Here the approximating hypothesis is an explicit tree, and the cost in the limit is its logarithmic leaf count under the uniform distribution. The arguments give no claim of priority.


## Reproduction and formal scope

From the code directory run `python3 -B -m unittest -v test_xor_discount`. From the lean directory run `nstack-extra lean DiscountProduct.lean` with its pinned 4.19 toolchain. The Lean theorem proves the upper bound for an adaptive interleaving from the separate stopping and splitting inequalities using integer scaling. Its axiom audit lists only `propext`. The concrete conditional biases, matching lower bound, probability estimates and limiting exponent have written proofs.
