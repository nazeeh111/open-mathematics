# Nine minimal binary branches cannot supply the balanced marginals

For **every** nine-label support on the benchmark ternary graph, an AME coupling requires at least one binary branch with more than 16 occupied words in every common product basis of the eight qubits. This applies to all 729 surviving displacement functions and allows arbitrary complex phases. The [sharp single-branch gap](small-branch.md) raises this requirement to at least 24. An elementary first step already excludes 17: on a perfect cut the scaled flattening is unitary, and a unitary with exactly one extra nonzero entry would have two columns overlapping in exactly one row, contrary to orthogonality.

The [minimum-cut equations](graph-differences.md) require nine equally weighted normalized binary branches. Each is perfect on the three cuts separating two whole matched pairs from the other two. Suppose all branches have 16 words in the chosen product basis. On each of those cuts every row and column then has exactly one word and every probability is 1/16. Regard each matched pair as a symbol of size four. Projection onto any two of the four symbols is bijective. In the first two symbols as coordinates, the last two are therefore orthogonal Latin squares of order four.

## Finite reduction to binary linear algebra

Number the symbols by their two physical bits. The [input generator](binary_array_directions.py) enumerates all 576 Latin squares as ordered tuples of four row permutations with distinct entries in each column. Among the 3,456 unordered orthogonal pairs, all 144 participating squares are affine functions of the four input bits: the script reconstructs each table from its constant and its four coordinate increments. Thus each branch is a translate of a four-dimensional binary linear subspace. Its first two coordinate pairs may be fixed as the standard basis of the four parameter bits. Each remaining pair has independent restrictions to either input pair, and the last two pairs together must span the full dual space. These tests leave exactly 432 directions.

For every nonempty bit mask of size at most four, four-uniformity of the mixture requires its diagonal Pauli expectation to vanish. On a uniform affine array this expectation is zero unless the mask annihilates the direction, in which case it is a sign depending on the translate. Reducing the sum of the nine signed expectations modulo two eliminates both the translates and the signs. Thus the binary incidence vectors of the nine directions on all low-weight masks must sum to zero. Cancelling repeated directions leaves an odd number of distinct vectors, at most nine, with zero sum.

## Exact odd-dependency search

Only 96 masks occur, yielding 432 distinct incidence vectors. Permutations of the four pairs and exchanges of bits within pairs preserve mask weight and incidence. The generator constructs their four direction orbits. The [checker](binary_array_parity.cpp) finds no odd zero sum of size one, three, five, seven, or nine.

Specifically, a smallest odd dependency has no dependent proper subset: deleting an even dependency leaves a smaller odd one, and an odd subset is already smaller. Relabel its first vector to one of the four representatives. While more than three vectors remain, take a nonzero bit of the current partial sum. At least one remaining vector must contain it, so branching over every such unused vector retains a completion if one exists. To finish, look for the remaining sum among all triples of distinct vectors. A 64-bit fingerprint table accelerates rejection; each positive lookup is checked on all 96 bits. The algorithm allows a terminal triple to overlap the prefix, which could only yield a shorter odd dependency after cancellation. Sizes one and three are tested directly. This supplies the contradiction without assumptions on the branch phases.

To reproduce from the problem folder:

```sh
python3 -B binary_array_directions.py > /tmp/ame-array-directions.txt
c++ -O3 -std=c++17 binary_array_parity.cpp -o /tmp/ame-array-parity
/tmp/ame-array-parity < /tmp/ame-array-directions.txt
```

Larger binary branch supports can still realize the three required cut spectra. Their simultaneous compatibility with all eight-party marginal identities remains open.
