# All central permutations in the size-32 splice

For the prefix counts from [the four-block splice](../splice.py), let f(S) count the admissible prefixes under the available set S of 16 indices. The objective for a central permutation π of these indices is

$$J(π)=\sum_{S\subseteq[16]} f(S)^2 f([16]\setminus π(S))^2.$$

Its exact maximum is **104,310,534,400**. This computation covers the four canonical blocks and all central permutations in this objective.

Partition the 16 indices into eight pairs using the first-round XOR difference 1. Let P(X) be the union of the pairs indexed by X. There are nonnegative integers h(X) such that

$$f(S)^2=\sum_{P(X)\subseteq S} h(X).$$

Indeed, a prefix specifies a subset of first-round pairs. Take two ordered prefixes and count the pairs of prefixes according to the union X of their two first-round supports. Both are admissible for S exactly when P(X) is contained in S. The script also verifies this identity for every S using Möbius inversion.

Draw the two edges of each input pair to their destination pairs under π. The result is a bipartite multigraph of degree two on both sides. Alternating the edges of each cycle, including two parallel edges, splits this graph into perfect matchings giving permutations a and b of the eight pairs. In the product expansion of J(π), the term indexed by X,Y asks for all of P(X) to lie in S and for all of the preimages of P(Y) to lie outside S. When a(X) and b(X) both avoid Y, these required sets are disjoint and there are exactly

$$2^{16-2|X|-2|Y|}$$

choices of S. All other terms vanish. With a pair-preserving central permutation that sends both endpoints of each input pair to the pair designated by a, the requirement reduces to a(X) disjoint from Y. Every originally allowed term has the same weight, and additional terms have nonnegative weights. Thus some pair-preserving permutation dominates any given π.

The [enumerator](splice-search.py) sums over all 40,320 pair permutations using the subset transform to evaluate the inner sum. It finds twelve distinct scores. Exactly 128 pair permutations attain the identity score. From this folder, run `python3 splice-search.py` and compare with the [recorded output](splice-search.txt).
