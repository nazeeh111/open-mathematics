# Verification of pentagonal openings with quadrangular regions

These files accompany the [article](../square-forests.pdf) and its [LaTeX source](../square-forests.tex). The geometric input is a subdisk of an actual far disk, with each solved quadrangle represented by a full table. The computation never assigns coordinates to a virtual site or the cap.

Theorem 1.2 gives **all ten double requests and at least nine single requests** under the forest hypothesis. Theorem 7.2 locates a remaining obstruction to sufficiency at a cyclic component. Proposition 7.3 extends an arbitrary sufficient input to a full pentagon. This is a partial result on TOPP 29.

## Replay

Work in this directory. Use a C++17 compiler with the GCC or Clang population count and trailing-zero builtins, Python 3.10 or later and a current Node.js with BigInt. No downloaded libraries or data are needed. Keep Python assertions enabled.

```sh
scratch=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Werror verify.cpp -o "$scratch/verify"
"$scratch/verify"
python3 -B small_check.py > "$scratch/small.txt"
node width.mjs "$scratch/small.txt"
python3 -B move.py
python3 -B frame.py
```

The first executable has no arguments. Its checks use exceptions and remain active with compiler optimizations. The JavaScript calculation reads just the three lists printed by the Python strip checker. It has no dependency on the C++ output.

## What the checks mean

A word such as `0312` means the two pairs 03 and 12. The order of each pair and the order of the pairs are increasing. Words are sorted lexicographically, starting with the empty word. The bit at a word's index records its presence in a table. An ordinary subregion cannot serve the empty request. Only an unused identification of contacts or a placeholder for an argument of arity zero uses that word.

The main program [verify.cpp](verify.cpp) constructs every seed table. It assigns two used sides per retained ordinary triangle. It tries all required edge directions for a candidate set of blocked triangles subject to the angle conditions. A join glues paths only when every shared side occurs twice or never and no circuit is formed.

The following counts include ordered choices, with no quotient by reflection.

| Calculation | Number checked | Full tables | Minimum size |
| --- | ---: | ---: | ---: |
| Red triangle | 3,933 | 3,933 | 20 |
| Red square | 970 | 970 | 20 |
| Blue square | 365,266 | 365,246 | 19 |
| Ordinary blue center without three consecutive J | 4,163,248 | 4,160,297 | 19 |
| Run of three before moving the center | 26,191 | 26,041 | 18 |
| Run of four except the ring of five | 7,878 | 7,778 | 19 |
| Additional joins at the change of center | 374 | 366 | 19 |
| Two short branches across a red chord | 306 | 306 | 20 |

The three small geometry lists have sizes 11, 26 and 16. The numbers of retained prefixes by width are 2, 37, 879 and 6,309. The ordinary open branches have 7 and 318 minimal tables and the blue letters have 6 and 230.

Exactly four three-letter products miss two singles. In each case the complementary prefix has record `2200`. Its width and weight are both two, and both end letters have positive width. Lemma 6.4 uses the structure of the actual prefix. For two stations of width one it tests the pair directly. For a single blue branch it moves the center through its edge. The 374 products are the 22 tests with the two stations and 352 with two runs of three. The other outcomes at the new center are already among the preceding cases.

For the all-J ring the C++ test joins the four-letter list to the last station. The twelve common requests cover all doubles upon rotation. Only three sets of two missing singles occur. A set of two single requests has five distinct rotations, proving the bound in Section 6.4.

## Independent calculations

[small_check.py](small_check.py) enumerates patterns by vertex coloring and solves the angular constraints by local incoming-edge subsets. An additional test of the fifteen ordinary triangles in the all-J ring gives all twenty requests. The counts 10, 5 and 0 refer to requests without an angular certificate using at most zero, one or two omissions.

[width.mjs](width.mjs) processes the grammar by increasing width, independently reproducing the prefix and center counts. Its histograms count missing requests and its type lists record which individual singles were absent. [move.py](move.py) directly recomputes the extra 374 products.

[frame.py](frame.py) verifies the new extension for the fifteen minimal sufficient tables. It checks triangles and chordless four-cycles directly in the added piece. For the first 24 steps it checks incidence, degrees, independence, the disjoint triangles and the distance lower bound in the capped spheres. Each printed row gives the step, vertex count, number of virtual sites, number of certified distant triangles and distance from the cap to the original opposite vertex.

The finite programs certify the table calculations. The geometry, the reduction to the listed configurations and the induction for arbitrarily many steps are proved in the article. No claim is made that the program checks those arguments in a proof assistant.
