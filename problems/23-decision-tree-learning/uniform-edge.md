# Uniformizing the edge-indicator hardness construction

**Partial result, 2 December 2026.** Nazeeh Abdul-Hadi specified that a hardness reduction must allow membership queries, uniform error and polynomial-size weakly proper hypotheses. Codex checked the edge-indicator reduction against those requirements and derived the bounds below. The unrestricted learning problem remains open.

[Koch, Strassle and Tan, Definitions 3.1, 7.1 and 7.2](https://arxiv.org/html/2407.01402) encode a graph edge by its two endpoints in an n-bit vertex indicator. The padded function requires additional bits to equal one at the selected endpoints. Their hard distribution assigns half its mass to positive witnesses. On the uniform raw cube the padded function has positive mass |E|·2^(−n−2ℓ): there are |E| possible first-layer words and 2ℓ additional required bits. For independent copies with positive mass p, their XOR has positive mass (1−(1−2p)^r)/2 ≤ rp. In particular polynomial repetition alone keeps the all-zero hypothesis accurate on large graphs with inverse-polynomial requested error.

## Biasing the decoded vertex bits

A natural repair is to decode vertex i as the AND of w fresh uniform bits. Then each vertex is selected with probability q=2^(−w), independently. The unpadded edge test has positive mass p=|E|q²(1−q)^(n−2). Taking q close to 1/n gives p of order |E|/n². The resulting positive witnesses are frequent enough to see by sampling. However an accepting decision-tree path must establish exactly which two vertices are selected. Otherwise a free block could change the number of selected vertices. The two selected vertices require w queries each and each rejected vertex requires at least one. Thus every exact tree has at least

    2^(n−2+2w) p = |E| · [2(1−q)]^(n−2)

leaves. This already applies to a graph consisting of a single edge, with a vertex cover of size one. For w=ceil(log₂ n), the YES representation can require exponentially many leaves. The same argument allows arbitrary nonconstant Boolean decoders with disjoint supports: every positive path must query at least one raw bit for each vertex.

## A bound allowing overlap, padding and XOR

More generally suppose H on uniform raw bits can be positive only when exactly two decoded vertex flags are one. Extra acceptance tests, including tests sharing raw bits with the flags, are allowed. If t nonconstant flags have pairwise disjoint dependency sets, every positive leaf queries at least d=max(t−2,0) bits. Indeed, if three of those sets are untouched, fix their raw bits independently to make the three flags one. The result stays inside the positive leaf and contradicts the weight condition. If all n flags have disjoint supports one can use d=n: at a positive point any untouched flag can be toggled by changing its private bits while leaving all other flags fixed. When flags read at most w raw bits and each bit is read by at most a flags, greedily selecting pairwise disjoint supports gives t≥ceil(n/(1+w(a−1))) provided all n flags are nonconstant.

Consider r such tests H_i on mutually disjoint raw inputs, with positive masses p_i and a common valid lower bound d>0 on queries in a positive leaf. If their XOR has an exact L-leaf tree, then

    L ≥ ∏ᵢ [1 + (2^d−1)p_i] ≥ 1 + (2^d−1) ∑ᵢ p_i.
    Pr[XORᵢ H_i = 1] ≤ (L−1)/(2^d−1).

To prove this, suppress repeated tests along paths. A leaf is a product of subcubes, one per copy. A constant XOR on this product forces each individual test to be constant on its own subcube, since one copy can be varied while all others are fixed. If J copies are positive on an input, its path depth D is at least dJ. Under uniform input each leaf at depth D has mass 2^(−D), so E[2^D] counts the leaves. Independence gives the product bound by taking expectations of 2^(dJ). Expanding the product and applying a union bound to the event that the XOR is one finishes the proof. Here the lower bound d must hold for every positive subcube (equivalently, for positive leaves in every exact tree), as it does for the flags above.

**Consequence for reductions.** Suppose a polynomial-time reduction makes a uniform-query circuit for this XOR. In YES instances it must be exactly computable by a tree of at most S leaves. In NO instances every admissible hypothesis, including the constant zero tree, must incur error greater than ε. Whenever (S−1)/(2^d−1)≤ε/2, the source promise problem can be decided directly by uniform queries to the circuit. Estimate the fraction of ones to additive ε/8 with failure probability 1/3 and compare with 3ε/4. Hoeffding gives O(1/ε²) samples. In particular, for S and 1/ε polynomial in the source length N, d=ω(log N) suffices asymptotically. Such a reduction from an NP-hard promise problem would already imply NP⊆BPP before invoking any learning algorithm. This argument leaves open constructions with a different NO guarantee, more strongly correlated flags, or a different positive-witness predicate.

## Allowing an approximate YES representation

For independent vertex encoders with a common selection probability q, a relative-error version survives. It applies to XORs of any number of independent copies. In each copy the only property needed is that a positive label implies even parity of the n flags. For any 0<d<n, define α=(1+|1−2q|^(n−d))/2 and c=(1−α)/α. Write p for the overall uniform positive mass of the lifted XOR. Every L-leaf predictor has error at least

    c · (p−L 2^(−d)).

On a leaf of total depth less than d, in each copy at least n−d entire flag supports are untouched. Their independent Bernoulli(q) values remain independent of the other flags after conditioning on the leaf. Their parity has absolute sign bias at most |1−2q|^(n−d). The chance of overall even flag parity inside that copy, and therefore its chance of being positive, is at most α. Across copies the conditional sign means multiply. If their product is negative, some negative factor has magnitude at most 2α−1, so the XOR's positive probability is also at most α. If their product is nonnegative, this probability is at most one half. This reasoning allows arbitrary extra acceptance tests in each copy, as long as a positive requires even flag parity.

On the shallow cells predicted positive, false-positive mass is at least c times true-positive mass. False negatives already count fully as errors and c≤1. Deep cells have mass at most L2^(−d), proving the bound after summing. In the AND encoding with q=2^(−ceil(log₂ n)), take d=floor(n/2), n≥2. Since 1/(2n)≤q≤1/2, one obtains c≥(1−exp(−1/2))/(1+exp(−1/2))>0.24. Achieving error at most p/10 consequently requires L≥(1−0.1/c)p2^d. This costs exponentially many leaves when the construction has raised the positive mass to inverse polynomial in n. If one instead allowed approximate YES circuits of error η, a polynomial-size tree would imply p≤η/c+L2^(−d). A density test would still decide the source promise whenever this upper bound is ≤ε/2 and the NO guarantee forces density above ε.

At the other extreme, a sampler that reads only k uniform seed bits in total yields a target with an exact full tree of size 2^k. When k=O(log N) the entire tree can be written using polynomially many membership queries for every graph. Repeating a base sampler r times yields an exact tree of size at most 2^(kr); this last bound is polynomial only when kr=O(log N). Thus replacing vertex indicators by short edge indices has a separate output-size issue. The analysis gives no uniform-distribution hardness barrier for arbitrary decision trees.

## Finite checks

From the code directory run `python3 -B -m unittest -v test_uniform_edge`. The checks enumerate encoded inputs and positive certificates on small examples, including overlapping flags, and compare an exact optimal-tree recurrence to the independent-copy lower bound. A separate check verifies the conditional parity bound on shallow cells for two biased copies. The general statements above have mathematical proofs. They are not part of the existing Lean verification.
