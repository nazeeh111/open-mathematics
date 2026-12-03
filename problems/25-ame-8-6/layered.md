# Two four-party parents with four pair gates

Prepare two independent AME(4,6) tensors with sites indexed from 0 to 3. At each index apply a unitary to the corresponding pair of sites, keeping two outputs. For any cut separating two complete pairs from the other two, the reduced state is flat: each parent contributes a flat two-site marginal, and the pair gates act separately on the halves of the cut. This proves three perfect complementary cut pairs for the normalized eight-party output.

Use Pandya's 60-entry real tensor for both parents and every pair gate. Allow independent permutations of the four tensor legs at all six positions of this network. For every such orientation **all 24 complementary cuts with one complete pair on each side and two split pairs fail**. Thus at most 11 of the 35 pairs can be perfect. The direct orientation (unchanged parent labels, gate inputs the first two table indices and outputs the last two) also fails all eight cuts that split every pair, yielding exactly three perfect pairs.

## Exact diagonal witness

Fix a cut that retains both outputs at one pair, one output at each of two other pairs, and neither output at the fourth pair. Undo the unitary at the intact pair and measure its two inputs in the computational basis. This is a basis change within the retained subsystem and preserves a flat marginal. The unitary at the discarded pair disappears under the partial trace.

The [verifier](layered.cpp) enumerates the two parent words and the two gate entries on the split pairs, using the [shared coefficient table](ring_search.cpp) from [Pandya, Table 1](https://arxiv.org/html/2610.16673v1). For fixed retained outcomes, an exterior tuple records the two parent symbols at the discarded pair and the two unmeasured outputs at the split pairs. Whenever the paths for that outcome have distinct exterior tuples, its probability is exactly the sum of their squared magnitudes. The unscaled tensor entries have squared magnitude one or two. Both parents have squared norm 72, and the unscaled gate matrix has Gram matrix twice the identity. Hence the integer sum must equal $72^2\cdot 2^2/1296=16$ for a flat cut. This test also allows a missing outcome with sum zero.

Each ordering of the two parent tensors specifies how their four indices meet the intact, discarded, and two split pairs. Each ordering of the two split gates specifies their two inputs and retained and discarded outputs. All $24^4=331776$ choices have an outcome with distinct exterior tuples and squared-weight sum different from 16. The same argument covers arbitrary phases on the nonzero entries if the parents remain normalized and the pair gates remain unitary. Internal symbols on each bond are identified as labeled in the table.

For the direct orientation the verifier also measures one output on each of the four pairs. It enumerates the eight complementary choices. Each has an outcome with distinct exterior tuples and squared-weight sum different from $72^2\cdot2^4/1296=64$. Consequently none of these additional cuts is flat.

Run in this directory:

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra layered.cpp -o /tmp/ame25-layered
/tmp/ame25-layered
~~~

Other four-party gates and parent states could give different results. The [prime-field control](layered-control.md) attains all 35 perfect cut pairs using this network at another local dimension.
