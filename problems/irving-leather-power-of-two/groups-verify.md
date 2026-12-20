# Verification of the results for groups of eight

For $n=8m$ with $m$ a power of two, the paper allows every participant to reorder **every** aligned block of eight entries of the binary rankings. It also allows the specified exchanges of groups along a binary tree. At 32 couples the orders of the four groups can come from **any** complete strict four-couple profile. At 64 couples, for an arbitrary eight-couple profile of groups, the result proved here requires distinct first choices on each side in each local cell. This last condition is unnecessary when the groups have binary orders.

In each of these classes the maximum is $I_n$. The maximum for a family omitting a pair is $I_n-D_n$, with $D_8=20$ and $D_{2s}=I_sD_s$. The only larger counts of the whole stable family are $I_n-9D_n/10$, $I_n-7D_n/10$ and $I_n$. The examples are explicit complete rankings. These conclusions do not assume an unrestricted upper bound at sixteen.

| Couples | Missing pair | Third | Second | Maximum |
|---:|---:|---:|---:|---:|
| 8 | 248 | 250 | 254 | 268 |
| 16 | 190112 | 190648 | 191720 | 195472 |
| 32 | 103262804480 | 103367577472 | 103577123456 | 104310534400 |
| 64 | 29612871854099900530688 | 29623800780886107455488 | 29645658634458521305088 | 29722161121961969778688 |

The number 268 at eight is due to [Jamar Johnson](https://doi.org/10.5281/zenodo.24759637). The loss at eight, the classification above 248, the two-group bound, the examples and the pattern decomposition are due to [Tohid Atashbar](https://doi.org/10.5281/zenodo.25362882). His corresponding block theorems permit every first block of eight or all blocks of four. The paper here uses intermediate estimates of his two-group proof, a four-group inequality for three overlapping intervals, and the [classification for crossing layers](bridges-verify.md). Section 7 gives a separate comparison for more general group orders. See also the [earlier proof by changes of cut](changes-verify.md).

## Running the tests

Use Python 3.10 or later, with no packages or external inputs. Run from this problem directory. The tests use assertions. All three programs were tested with assertions enabled. The second uses the first by relative filename.

~~~sh
set -eu
out=$(mktemp -d)
cp group-profiles.py group-patterns.py group-inequalities.py "$out"
for f in group-profiles group-patterns group-inequalities
do
    python3 -I -B "$out/$f.py" > "$out/$f.txt"
    cmp "$out/$f.txt" "$f.txt"
done
~~~

The [rankings](group-profiles.txt), [patterns](group-patterns.txt) and [integer comparisons](group-inequalities.txt) have SHA-256 digests, respectively,

~~~text
fcdbdc0914b29ba36c240f5dd94ebb6c4f125c12ea53bd32b7fabe9875d7435f
41202946cdcfa6d8f6477460c8e01b8b500218bbd774944169a0a8a889350018
d234fd15c08f2e5545d53b972ea8ed8e652d7480551a5d4f2b63fd352cf1d301
~~~

### Counting directly from complete rankings

[group-profiles.py](group-profiles.py) builds each of the four examples at eight, sixteen, thirty-two and sixty-four. In the output `change` is zero for the original instance, four or eight for the number of men interchanging the entries in zero-based positions 1 and 2, and $-1$ for women 0 and 1 interchanging the first two entries. For 4 and 8 the women's lists are also rebuilt by reading the modified sequence of matchings in reverse. Leaving the women's original lists in place would give only 238 and 217 at order eight. The last change removes exactly the pairs $(n-2,1),(n-1,0)$. The code checks every preference list as a permutation.

The general counter uses the usual stable matching lattice with larger ranks worse for the men. It makes no use of the group identity, the recurrence for the answer, the hypothesized shape of the rotations or a count from the literature. The following facts explain the algorithm.

1. For a man $i$ require his rank to be at least $t$. Delete his better edges, and for each skipped woman delete all edges to men she likes no better than $i$. A stable matching satisfying the constraint must obey every deletion. A perfect stable matching after deletion remains stable originally. The skipped women strictly prefer their partners to all the men thus excluded. Deferred acceptance with men proposing finds the least stable assignment subject to this constraint if one exists. Failure of perfect coverage excludes such an assignment by invariance of the matched sets. If the least assignment has rank $b$ at $i$, it is the least one for every constraint at this man from $t$ through $b$.
2. Keep the distinct least assignments except for the unconstrained least one. Each is join-prime because passing its defining threshold is equivalent to lying above it and the join takes coordinatewise maximum ranks. Every stable assignment is the join of the witnesses below it and the least assignment, as can be seen one coordinate at a time. Thus the downsets in this order of witnesses count stable assignments without multiplicity. The witnesses and the least assignment also contain exactly the stable pairs. A threshold for the rank of any stable partner realizes that rank.
3. For a set of remaining witnesses the counter factors over comparability components. Within one component it chooses a witness and either takes its inclusive past or excludes its inclusive future. Integer masks record the two sets. A heuristic for the choice of witness affects only running time. Identical remaining sets reuse the same exact integer count.
4. At eight and sixteen enumerate every downset of the witnesses, reconstruct its assignment, and check bijectivity, distinctness and absence of a blocking pair. At eight compare with all $8!$ assignments. At sixteen compare with a separate exhaustive search. Each branch fixes one man's assignment and removes choices reusing his partner or giving a blocking pair with that fixed choice. No possible completion can restore a removed choice. Each leaf must remove one assignment from the first set, and the final set must be empty. The printed digests use the concatenation of lexicographically sorted assignments with one byte per woman, in order of the men. At 32 and 64 the counter counts downsets without listing every assignment.

The counter also tests 15 scheduled profiles over two, four and eight groups. These include changes in every cell, independently scrambled rankings and different identifications of the local labels. It constructs the restricted markets from the actual lists and compares the three-interval expression with a separate count on the whole market at each node. For instance the shuffled order-64 market has 744 locally stable pairs and 1,158 globally stable pairs. The proof must allow these 414 additional pairs.

### Checking the change of group order

[group-patterns.py](group-patterns.py) is a separate calculation of the rectangular sums. It enumerates all stable group matchings by checking permutations, then every compatible ordered pair and its alternating cycles. A proposal calculation determines the set matched to each possible short side. Exhaustive search counts the local assignments on that output, excluding any short participant's choice below an unmatched long participant. In each cycle, each proposed set of women in the first leading cell determines the next by taking complements of outputs twice. The set sequence must close. The checker compares the resulting exact total with the count from the original full preferences.

For a market consisting of one cycle at group level, the program also computes the incidence vectors of every label across the closed sequences. Sorting them gives a simultaneous identification of labels. It constructs the two-copy sixteen-couple profile from each row under this identification and checks the lower count supplied by copying and the upper bound 195,472. An initial diagnostic compared the size of the input to the size of the trailing output. It failed on the first swap. The corrected test uses the complement of that output. All counts in the log use the corrected check.

The 23 profiles include cycles with 2, 3, 4, 5 and 8 groups per side and two outer histories at each of 4 and 8 groups. The binary example on eight groups has 1,713 patterns and 28 distinct cycles. The program also enumerates the 48 no-return chronological sequences of six swaps on four groups. All use three rounds, with the first pairing repeated in the last round.

### Rational inequalities

[group-inequalities.py](group-inequalities.py) works in integers, using $Q=400\cdot268^2$ to clear the edge denominators and $40Q^2$ for the payments. It checks all ordered pairs of allowed cells, including fictitious counts. There are 256 ordinary types (0 to 254 and 268) and 249 marked ones (0 to 248). For the four objectives it minimizes independently over length-four rows, keeping the final cell and whether a nonmaximal count or a marked cell has occurred. This suffices because the next contribution uses only two consecutive cells and their position. It covers $505^4=65{,}037{,}750{,}625$ rows. The minimum one-row bound in the marked case is exactly $61085/300763=D_{32}/268^4$. In addition it checks all six placements of two deviations in a column, including zero deviations, and a grid of 160,000 general columns. The written inequalities and Lean proofs apply beyond that grid.

## Checking the external inputs

All references here to Atashbar use [version 1.7 of The Cost of a Missing Stable Pair](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565). Source and comparison files should both be taken from this revision. These replays check his computations. They reuse his programs and are not independent reimplementations of those programs.

* For two full cells, Lemma 102 compares the squared products of filter counts with their two full counts and cost caps. The `split16.cpp` replay agrees in all 223 lines, with 2,129 and 1,365 undominated vectors and zero positive excess for each pair of caps. At a cell with distinct first choices the same comparison is used after extending the rectangular assignments by the absent short participants' first choices. The cap of 248 for a cheaper prefix can safely be increased to 268 in this application.
* For the other cases we checked the specific uses of Propositions 202, 203 and 205 and the end of the proof of Theorem 3. The small-count case uses the actual opposite table. The later comparison is on the actual table below a capped majorant. In particular Proposition 205 bounds the sorted functional of the **capped** table. The paper now makes the cap explicit. For a nonfull cell the ordinary prefix cannot have cost 56, as its cycles would already visit all 64 pairs in the cell in the pure part of the chain.
* We reproduced all lines in the eleven relevant files of the form `results/halves_*.out` below, normalizing line endings. The kernel handoff has 10,040,488 bytes and SHA-256 `c3f3e00dc81903ea5a783e4b4e2e6bdbf188d99aae17e1587a8cff74001824a9`. The independent check supplied by Atashbar reports 163,209 cases, 10,467,199 upper sets and zero discrepancies. The completed refinement report has 21 lines and certifies all refinements. We discarded an interrupted one-line prefix of that report.
* The exact order-eight inputs are Theorems 1 and 22 of that paper. For the maximum we also have [Johnson's separate computation](johnson-check.py) and the [local comparison proof](changes-verify.md). The [crossing-layer proof](bridges-verify.md) specifies the inputs to the last step when all cells are full.
* We also compared all 168 lines of the output of `high.cpp`, including 1,641,339,769 steps in the classification. The reported genuine score paths number 51 at 250, zero at 252, 24 at 254 and 12 at 268. These are paths in the computation. They need not be distinct profiles. The outputs of `spectrum.py`, `second.py`, `third.py` and `xor_family.py` also agreed in every line.

For reproduction, set `src` to the absolute path of that external checkout. The following commands use GNU C++20, Python 3 with NumPy for `triples.py`, and a new output directory. On platforms without `bits/stdc++.h` provide the standard C++ includes through an equivalent compatibility header. No result files are read during the search except for outputs of earlier steps. The comparison at the end accepts either convention for line endings.

~~~sh
set -eu
test "$(git -C "$src" rev-parse HEAD)" = fd49202220486f0ab53c4bd7c5f66478db7ed565
h="$src/code/halves"
out=$(mktemp -d)
cd "$out"
for f in seven prefix small kernels compare_kernel_scores lift shapes
do
    g++ -O3 -std=c++20 "$h/$f.cpp" -o "$f"
done
for f in split16 high
do
    g++ -O3 -std=c++20 "$src/code/$f.cpp" -o "$f"
    "./$f" > "$f.out"
done
for f in spectrum second third xor_family
do
    python3 -I "$src/code/$f.py" > "$f.out"
done
./seven > halves_seven.out
python3 -I "$h/low.py" halves_seven.out > halves_low.out
./prefix > halves_prefix.out
./small > halves_small.out
./kernels > pending.txt 2> halves_kernels.out
sha256sum -c "$h/pending.sha256"
./compare_kernel_scores w8 pending.txt > halves_compare.out
./lift < pending.txt > halves_lift.out
./shapes > halves_shapes.out
python3 -I "$h/operators.py" > halves_operators.out
python3 -I "$h/count_layers.py" > halves_layer_counts.out
python3 -I "$h/triples.py" > halves_triples.out
python3 -I - "$src/results" <<'PY'
from pathlib import Path
from sys import argv
files = sorted(Path.cwd().glob("*.out"))
assert len(files) == 17
for f in files:
    rows = f.read_bytes().splitlines()
    assert rows == (Path(argv[1])/f.name).read_bytes().splitlines(), f
    print(f.name, len(rows))
PY
~~~

## Lean 4

Use the project [Lean setup](lean/README.md), with Lean and mathlib v4.19.0. The new files use the finite rank-permutation model of [SmallCases.lean](lean/SmallCases.lean) or elementary arithmetic and finite set arguments. From the `lean` directory, after fetching the project dependencies, use

~~~sh
set -eu
work=$(mktemp -d)
for f in SmallCases GroupCell GroupRow GroupColumn GroupMarked GroupOne GroupProduct GroupThreshold GroupPacking
do
    lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean -j1 -s 65536 -DwarningAsError=true -o "$1/$2.olean" "$2.lean"' sh "$work" "$f"
done
~~~

| Module | Formal scope |
|---|---|
| [GroupThreshold](lean/GroupThreshold.lean) | Derives equality of the two threshold counts from stability, invariance on paired groups and the forced earlier threshold. The schedule hypotheses quantify over actual complete strict rankings. |
| [GroupCell](lean/GroupCell.lean) | Bounds on the capped edge costs and the three scalar bounds for the column payment. The structure `Cell` encodes rational numerical hypotheses, including the two small-order gaps. |
| [GroupRow](lean/GroupRow.lean) | The row inequality for the two-fifths estimate, by cell type and whether the cap is active. |
| [GroupColumn](lean/GroupColumn.lean) | The four-cycle estimate, unit coefficients, and the six placements when at most two entries differ from one. |
| [GroupMarked](lean/GroupMarked.lean) | Ordinary and marked row estimates, including the stronger bound for the sparse column estimate. |
| [GroupOne](lean/GroupOne.lean) | The one-row inequality and the marked-cell loss at sixteen given the numerical local comparison. |
| [GroupProduct](lean/GroupProduct.lean) | The product estimate, ratio propagation and induction through the two overlapping quarters from the displayed local bounds. |
| [GroupPacking](lean/GroupPacking.lean) | At a fixed marking, weights of disjoint replacements sum to at most one if each mark has at most two choices. The statement allows two different choices with the same set of marks. |

We compiled all nine files including `SmallCases` from source in an empty directory with the pinned Lean and mathlib cache, with warnings fatal. The theorem reports use only `propext`, `Classical.choice` and `Quot.sound`. There are no admissions, problem-specific axioms or native proof evaluations. As a negative control we used `norm_num [b]` on the false strengthening $21/268\le (b+(20/268)^2)/2$ with $b=10320/71824$. The kernel-checked calculation leaves the goal `False`, so the example fails to compile as intended. The external classifications, the reduction to rectangular counts, the recursive geometry, the pattern encoding, the expectation over markings and the complete assembly of the theorems are outside the formalization.

## Review and contributions

Separate fresh-context Codex reviews considered the structural proof and cited estimates, the rational inequalities and induction, and the extension to arbitrary orders of the groups. The structural review identified the need to distinguish the capped and uncapped tables. The arithmetic review independently minimized the row functions and checked the transition geometry. The review of Section 7 checked the pattern rules on all 46,656 strict profiles of order three and on 10,000 sampled profiles of order four. It also tested the two binary group profiles, including 120,441 markings at order eight. The four-group history check in that review included all 1,859 ordered no-return histories from the identity, allowing non-swap cycles. A separate code review compared 140 small profiles, 1,536 rectangular entries and the individual squared contributions in ten copied markets with independent tests. It also reproduced the twelve row minima. These comparisons of individual rectangles extend the aggregate tests in the released program. The reviewers took the cited external results as inputs. These are bounded project reviews. The paper has not received an external referee report.

Nazeeh Abdul-Hadi selected the problem, directed the investigation beyond the unrestricted eight-couple case and specified the requirements for independent checks, formal verification and dissemination. OpenAI Codex developed the group comparisons, drafted the manuscript, wrote the formal proofs and test programs, and carried out the replays. The [prior-work record](prior-work.md) gives the status of the general conjecture and the external sources.
