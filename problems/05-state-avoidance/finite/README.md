# Exhaustive search with the alphabet left unspecified

For n = 2, 3, 4, 5, in every complete n-state DFA and for every initial subset S and target q, whenever q is avoidable from S it is avoidable from S within 2n−2 letters. The program establishes this finite claim by exhaustive enumeration. Strong connectivity and synchronization imply avoidability in the problem as posed.

From this directory run

```sh
c++ -O3 -std=c++17 paths.cpp -o .paths
./.paths > replay.txt && diff counts.txt replay.txt
```

## Why the search covers all alphabets

Relabel q as state zero. Write L for the tested bound. Any shortest avoiding word of length greater than L has a suffix of length L+1 which is itself shortest from the image just before that suffix. The program tries every nonempty initial image containing zero, up to relabeling. It builds all candidate sequences of the L+1 rejecting images S₀,…,S_L along this suffix, leaving the final accepting image unspecified.

1. Image cardinality never increases. If Sᵢ ⊆ Sⱼ for i < j, the suffix after Sⱼ works from Sᵢ, a shortcut. A permutation fixing zero preserves the entire problem. The lexicographically least relabeling of a full path has least prefixes, so prefix symmetry pruning preserves a representative.
2. The possible alphabet starts with all nⁿ functions. A letter omitting zero on Sᵢ for i < L would finish early. A letter taking Sᵢ into Sⱼ with j > i+1 would likewise shorten the path. Delete such letters. For each edge there must remain some letter with exactly the required image.
3. At a leaf, each of L exact edges and the final omission must have a representative letter. Branch on an unmet requirement with the fewest available representatives. Try every member, forbidding its earlier alternatives in that branch. Any realizing alphabet follows a branch given by its first included member. Extra letters can only shorten a distance, so once all requirements are met a subalphabet suffices.
4. At each branch, `shortcut` starts from each path vertex with its specified prefix cost, explores words in selected letters and tests whether a reached image already avoids zero or is contained in some Sⱼ whose required suffix would finish within L. These prefix and suffix words must exist in every completed branch. At a fully realized leaf the test includes ordinary shortest paths starting from S₀.

No branch survives for L=2n−2. At n=5, lowering L to seven gives 66 surviving branches. This positive control counts branches of the search, and the initial subset is allowed to vary. The five-state run at L=8 checks 521,184 alphabet branches after pruning. The finite computation has undergone source review and replay. Its enumeration is outside the Lean development.
