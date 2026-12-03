# A restriction on the four-site marginals of a missing codeword

Fix a product basis on seven six-level sites. For any pure three-uniform state, at most seven of the 35 four-site reductions can be diagonal in this basis. This applies to each normalized branch of any proposed AME(8,6), including after arbitrary local changes of basis.

**Proof.** The complementary three sites are maximally mixed. Thus each four-site reduction has exactly 216 nonzero eigenvalues, all equal to 1/216. If the reduction is diagonal, its measurement support consists of 216 equally likely words. Projection onto any triple is bijective, since the triple is uniform and itself has 216 possible words.

Suppose two diagonal four-sets share the triple T. Each of their remaining coordinates is a deterministic function of T on the joint measurement support. The resulting five-coordinate distribution therefore has exactly 216 equally likely words, and every triple projection is bijective. Fix a symbol on one of the five coordinates. Of the remaining words, exactly 36 survive, and every pair projection on the other four coordinates is bijective. Index the 36 words by their first two coordinates. The last two columns then give orthogonal Latin squares of order six, contradicting the classical nonexistence theorem. [Stinson](https://doi.org/10.1016/0097-3165(84)90044-X)

Consequently the complements of diagonal four-sets are triples with pairwise intersection at most one. Each consumes three of the 21 pairs, yielding the bound seven. Equality requires all pairs to occur exactly once. The Fano plane realizes this incidence pattern. Whether a quantum state realizes equality is a separate question. [Finite incidence check](seed_diagonal.py)

**Five-dimensional code test.** Let P be the projector of a pure seven-site code of dimension five detecting all errors of weight at most three. If it extends to dimension six, the normalized missing vector v must have, on every four-set B,
$$
\rho_B(v)=I_B/216-\operatorname{Tr}_{B^c}P.
$$
Indeed the equal mixture of all six codewords has marginal identity divided by 1296, by purification to AME(8,6). Thus two overlapping four-site partial traces of P that are diagonal in compatible product bases on a common triple, with product bases also on their respective fourth sites, certify failure of completion. In particular, a five-dimensional code with all four-site partial traces diagonal in one product basis cannot supply the desired state. The extension with unrestricted partial traces remains open. [General completion criterion](seed_closure.md)

## Quantitative form

For two four-sets sharing T, predict their fourth symbols by the most likely values given T. Let the two error probabilities be e and f. Then $e+f\ge 1/36$. This inequality uses only three-coordinate uniformity. To see it, condition on a fixed symbol of the first coordinate of T. The other two inputs are uniform on 36 pairs. The two deterministic predictions together with the inputs form a 36-row, four-column table. At least one of its six pair projections omits an ordered pair, since otherwise the table gives orthogonal Latin squares. The corresponding actual coordinate pair is uniform conditional on the fixed symbol, so its missing value occurs with probability 1/36. On that event some prediction must fail. Average over the fixed symbol and apply the union bound.

For a pure three-uniform state this gives a basis-dependent inequality with a basis-independent constant. Write $C_B=\|\rho_B-\operatorname{diag}(\rho_B)\|_2^2$ for squared Hilbert–Schmidt coherence. If p denotes the probabilities on B, the success probability of the optimal prediction is at least $216\sum_x p_x^2$, because each triple fibre has mass 1/216 and its largest conditional probability bounds its conditional collision probability. Since $\operatorname{Tr}\rho_B^2=1/216$, the error is at most $216 C_B$. Thus every pair of four-sets B,D sharing three coordinates obeys
$$
 C_B+C_D\ \ge\ 1/7776 .
$$
At most seven of the four-sets can have coherence strictly below 1/15552 in any common product basis, by the same pair-packing argument. The five-dimensional code test inherits the identical bound on the off-diagonal parts of its unnormalized partial traces.
