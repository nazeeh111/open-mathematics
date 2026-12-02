# Transitive substitutions of the seven-vertex Paley tournament

Replace each residue modulo seven by a nonempty increasing chain. Every edge between chains follows the Paley orientation (nonzero square differences 1,2,4). The [exact computation](paley_chain_search.py) finds a decreasing reversal in all 78,125 choices of chain sizes from one through five, allowing unequal sizes. The largest member has 35 vertices. The [transcript](paley-chain-results.txt) maximizes the minimum change over all size assignments at each largest block size. There is no bound on the size of an unrestricted counterexample from this calculation.

## Counting the boundary paths

Fix the representative from the last element of chain 0 to the first element of chain 1. Delete both endpoints, leaving residual capacities cᵢ. Compress the interior of any indirect path into its maximal runs of equal chain labels. Consecutive labels must follow a Paley arc. In the forward direction the first label is beaten by 0 and the last beats 1. The last element of 0 cannot start inside its residual chain, and a residual element of 1 cannot enter its first element. In the reverse direction the first label can additionally be 1, and the last can additionally be 0. These endpoint exceptions are essential.

For a vector r of run counts and a final label j with rⱼ positive, count words ending at j by summing the counts on r minus one occurrence of j over labels that beat j. Singletons use the allowed start labels. Sum over the allowed final labels, then subtract the reverse counts from the forward counts. Only nonempty interiors enter. Completing a simple path by the distinguished edge selects one rotation of a cycle.

For each word there are independently F(cᵢ,rᵢ) choices in chain i. Assign each residual vertex to a named run or to the unused class, requiring each run to be nonempty. The selected vertices have a unique increasing order in their run. Inclusion-exclusion gives F(c,r) as the sum of (−1)^(r−j) binom(r,j)(j+1)^c over j from zero through r. In particular a capacity smaller than r gives zero. Applying these finite sums one axis at a time computes the exact signed difference for all capacity vectors, using Python integers. The base automorphism k ↦ i+dk sends the distinguished pair to any other arc i → i+d. Pulling back the seven capacities therefore checks every boundary representative, even when the expanded tournament loses that symmetry.

Run the commands from the problem folder. The control constructs the full graphs for all sizes in {1,2} with total size at most nine and recounts cycles before and after each of the 21 boundary reversals.

```sh
python3 paley_chain_control.py
python3 paley_chain_search.py 5 | diff - paley-chain-results.txt
```

By the [boundary comparison](transitive-substitution.md), a nonnegative minimum would require a full counterexample check. In every tested case the minimum is strictly negative.
