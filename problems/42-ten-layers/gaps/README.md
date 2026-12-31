# Gaps in the binary outputs of a sorting network

**A restricted depth result.** Among 18-wire sorters that exhibit a gap of 14 at some cut, the minimum depth is 11. The [witness](gap18.txt) uses 83 comparisons. For an arbitrary 18-wire sorter the bounds remain **10 through 11**.

![Two comparable words differ at fourteen sites after five layers](cover.svg)

A cut is the state just after a chosen layer. Consider all words at that cut as the input ranges over all binary words. Order them coordinate by coordinate, with zero below one. A **cover** is a pair of distinct comparable words with no cut word strictly between them. Its **gap** is the number of differing positions.

In the example the two words arise from inputs with ones on the first and last wires, and on the other sixteen wires, respectively. At the fifth cut there are 346 distinct words. Requiring zeros at 1 and 17 and ones at 2 and 18 leaves just the pictured two. On the 14 middle sites they are constant and opposite. Other words of intermediate weight do occur.

## Reproduce the checks

From the parent problem directory or the root of the extracted replay archive, use Python 3.10 or newer.

~~~sh
python3 -B gaps/replay.py
~~~

No installation or solver is required. The command uses the standard library and writes no checkpoints by default. To resume, add `--state progress.txt` to both runs. Choose a new path on the first run. The optional file is a trusted local record of a consecutive sequence of checks. The program compares the input and program hashes, repeats the last completed check and continues. Omit the option to verify everything afresh.

For the witness alone, an independent scalar test takes one line.

~~~sh
python3 -B check.py 18 11 gaps/gap18.txt
~~~

Each line of the data is a matching of one-based wire numbers. The smaller key leaves each pair on the lower-numbered wire. No permutation is allowed after the last row. Both checkers test the binary cube. Every comparison commutes with thresholding. A threshold between inverted output values would therefore exhibit an inversion on a binary input.

| File | Depth | Comparisons | Cut | Gap | Inputs checked |
|---|---:|---:|---:|---:|---:|
| [Six wires](gap6.txt) | 5 | 12 | 3 | 2 | 64 |
| [Ten wires](gap10.txt) | 8 | 32 | 4 | 6 | 1,024 |
| [Eighteen wires](gap18.txt) | 11 | 83 | 5 | 14 | 262,144 |

[The second checker](independent.py) packs all inputs into bit columns and also propagates sets of words forward. It checks disjointness, every output, the complete list of cut sizes, the unique preimages and the absence of a word strictly between the two endpoints. It deletes each marked endpoint separately, checks both smaller sorters and checks that their common interior and contacts reconstruct the full network. The 17-wire projections of the 83-comparison network both have depth 11. Neither a catalogue of all 17-wire sorters nor any size restriction enters this argument.

## What the general bound says

Let $G(n,h)$ be the largest gap possible on $n$ wires when there are $h$ layers left to finish. The length of the opening is unrestricted. For $n\ge 6$ and $h\ge 2$ the answer is $\min(n-4,2^h-2)$, except at $n=2^h+1$ where it is $n-5$. For smaller $n\ge2$ or $h<2$ the answer is one. For example, the maxima at widths 8, 9 and 10 with three layers remaining are 4, 4 and 6.

[The construction](construction.py) gives the openings and the exact remaining layers. It checks 102 complete networks on two through eighteen wires, including the exceptional widths. It exercises the insertion procedure on 105 schedules and 7,827 interior words. [Small checks](tests.py) independently enumerate all images through width five, test joint realization of proper sublists of signals and reject 13 corrupted examples.

The general formula has a mathematical proof. Numerical tests illustrate its cases. For the restricted 18-wire lower bound the additional input is [Theorem 10.43, p. 87 of the endpoint paper](https://github.com/nazeeh111/open-mathematics/blob/9502d4630cff50fe6e379f4fda000a4e47df353a/problems/42-ten-layers/paper.pdf). A gap of 14 forces one further contact on each side of a marked first pair. That theorem excludes such a pair at depth ten. The short replay does not recheck the earlier lower-bound computations. In a full checkout at the [cited revision](https://github.com/nazeeh111/open-mathematics/tree/9502d4630cff50fe6e379f4fda000a4e47df353a/problems/42-ten-layers), the earlier [full replay](https://github.com/nazeeh111/open-mathematics/blob/9502d4630cff50fe6e379f4fda000a4e47df353a/problems/42-ten-layers/README.md#replay-from-a-clean-checkout) is `python3 -B replay.py` from the problem directory. It requires the proof files and a C++17 compiler.

## Sources

The gap examples come from a search that compares the two extremes of a separate pair against the extremes of a larger block. The 18-wire opening uses four rounds of comparisons on the four-dimensional cube in that block. Five inactive comparisons were removed from the search output. The displayed counts refer to the reduced network.

The 17- and 18-wire controls come from [Bert Dobbelaere's tables](https://bertdobbelaere.github.io/sorting_networks.html) under the [included license](../networks/LICENSE). Sherenaz W. Al-Haj Baddar and Kenneth E. Batcher gave [the eleven-layer upper bound](https://doi.org/10.1142/S0129626409000092). [Thorsten Ehlers and Mike Müller](https://arxiv.org/abs/1501.06946) established the depth of 17 inputs. Fixing a maximum on the last wire gives the lower bound of ten on 18 inputs. The [public record](https://leapsinbounds.org/constants/sorting-network-depth-18/) distinguishes this literature bound from its separately checked certificates.
