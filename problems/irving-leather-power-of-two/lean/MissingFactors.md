# Missing factors across four marked units

`MissingFactors.lean` counts the edges of a family of f perfect matchings between eight men and eight women, grouped into four units of two on each side. Every matching avoids the four diagonal unit cells. A bin ij combines the i-to-j and j-to-i directed cells. Its capacity is eight distinct edges.

Each factor contributes two outgoing and two incoming edges at each unit. If all four incident bin sums equal d, adding the two degrees at the ends of bin 01 and subtracting the two opposite degrees gives 2b₀₁ = 2b₂₃. Applying the same calculation to the other two opposite pairs gives b₀₂ = b₁₃ and b₀₃ = b₁₂. One representative from each pair sums to d. The triple omitting any one of the four units contains one representative of each pair, so it also contains exactly d edges. In the factor application d = 4f.

Suppose that in each bin D, at least k(D) places are already required, giving b(D) + k(D) ≤ 8. Since b(D) = b(Dᶜ), their common value is at most 8 − max(k(D), k(Dᶜ)). The three upper bounds must therefore sum to at least 4f. This yields the test in the [missing-factor recurrence](../missing-factor.md).

The Lean proof starts with actual permutations of the eight participants. It counts edges with multiplicity, so its degree and triple identities also apply to repeated factors. In the application, factors are pairwise edge-disjoint and avoid all edges reserved by the two histories. Those facts and the separate history enumeration justify the six capacity hypotheses. The proof does not assume that every vector passing the necessary capacity test corresponds to a history.

Run `lake env lean MissingFactors.lean` under the pinned Lean 4.19.0 package.

The converse `Bins.roomExact` characterizes the six-bin relaxation. Once each required cost is at most eight, a nonnegative integer bin vector of common degree d meeting all six capacity constraints exists if and only if d is at most the sum of the three complementary capacities. The construction allocates the required d across the three opposite pairs in turn. Additional information about individual edges or realizable histories can strengthen this relaxation.

The local replay exited successfully. All six printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.
