# Two layers to go

**How many fixed endings are needed for every prefix on 18 wires?** The minimum is **945**. If a problem and its mirror image count together, the minimum is **489**. A shorter list of **269** profiles suffices if one of the two matchings can be chosen after seeing the prefix. This second count is also sharp.

These statements allow prefixes of any depth. They leave the unrestricted depth at **10 or 11**. A ten-layer solution could use up to 90 comparisons. The checks allow every pair of wires and every idle pattern, with no extra bound on size.

## Follow one input

![Six wires carrying 101100 through five matchings. Positions two and five are wrong after the middle layer. A single comparison puts both right.](six.svg)

Read each column of bits from top to bottom. Each line joining two dots is a comparator. The smaller bit leaves on the upper wire. Comparisons numbered together happen at the same time. Brown lines exchange unequal bits on this input.

After the first three layers we have `010101`. Three bits are zero, so we want `000111`. Only wires 2 and 5 disagree. The last matching $F$ compares 2 with 3 and 4 with 5. It has no way to move a bit across the boundary between 3 and 4. The preceding matching $V$ must therefore compare 2 with 5. If another input forced wire 2 to take a different partner in that same layer, this ending would fail.

The six-wire example is case 2. To recover the network in a fresh directory containing the extracted archive, supply the one middle layer and check the result.

~~~sh
printf '1,2 3,4 5,6\n' > middle.txt
python3 -B endings/joint.py --width 6 --case 2 --middle middle.txt > six.txt
python3 -B check.py 6 5 six.txt
~~~

The result has five layers, 14 comparisons and 64 sorted binary inputs.

## Replay

From the extracted archive or from `problems/42-ten-layers` in the checkout, use Python 3.10 or later and a C++17 compiler with the integer and bit-count operations provided by GCC or Clang. The compiler defaults to `c++` and can be set with `CXX`. No packages, solver or network access are needed.

~~~sh
python3 -B endings/replay.py
~~~

The full replay recomputes the finite checks. The 134 cases on 13 wires take most of the time. The alternatives below run a shorter check or create a local checkpoint for a long one.

~~~sh
python3 -B endings/replay.py --part library
python3 -B endings/replay.py --part six --state ends.progress
~~~

Repeat the second command after interruption. It checks a fingerprint of the code, data and requested jobs and repeats the last completed job. Earlier entries are trusted. For a fresh verification omit `--state`. The two independent six-layer programs can also be run separately with `--engine main` or `--engine audit`.

## What the three counts mean

A **fixed ending** consists of two specific matchings. The prefix may connect to their inputs by a permutation chosen once for the whole prefix. Carrying wire labels forward eliminates that permutation. The output is sorted on the original wires.

The proof has two parts. One listed entry can replace a given ending for *every* prefix it accepts. Conversely, each listed entry has a witness prefix accepted by no other listed entry. Together these facts rule out replacing two entries by one arbitrary ending. The proof works at every width. The witnesses need not be short.

A **profile** marks each boundary $k$, between wires $k$ and $k+1$. A level consists of the words with exactly $k$ zeroes.

| Mark | Requirement |
|---|---|
| `S` | The last matching compares these adjacent wires. |
| `T` | The preceding matching must sort the level. |
| `.` | The level must already be sorted before the two layers. |

A single matching $V$ must work on all levels outside `S`. For a proposed prefix, list the words on which each wire differs from the sorted word. On a `T` level every nonempty list on one side must be matched by an identical list on the other. The resulting pairs must be disjoint, even across different levels. This is an exact test on the full image of a comparator prefix. The six-wire example has marks `TSTST`.

## What remains on 18 wires

There are 651 opening types before reflection and 411 after reflection. The reflection operation reverses the wires and complements bits. It must act on the opening and ending **together**. Of the 651 openings, 171 are fixed. Of the 269 profiles, 15 are fixed. Hence there are $(651\cdot269+171\cdot15)/2=88{,}842$ pairs to consider before further restrictions. Each pair still permits six arbitrary middle matchings. The count describes a complete list of cases. A sorter could belong to several.

To see a case, use the following command. Numbering starts at zero. Omitting `--case` streams the list without writing a file.

~~~sh
python3 -B endings/joint.py --case 0
~~~

To check one proposal, add `--middle FILE` with one matching per line, using one-based `i,j` pairs separated by spaces. A blank line represents an entirely idle layer. A successful proposal prints the full sorter. Failure of one proposal leaves the case open.

The next commands find a two-layer completion after nine layers and prove that none exists after eight. The input is [Bert Dobbelaere’s eleven-layer network](https://bertdobbelaere.github.io/sorting_networks.html#N18L78D11).

~~~sh
python3 -B endings/endings.py 18 networks/18.txt --layers 9
python3 -B endings/endings.py 18 networks/18.txt --layers 8
python3 -B check.py 18 11 networks/18.txt
~~~

## How the proofs are checked

- [endings.py](endings.py) generates the list by strings of components. [kernels.py](kernels.py) and [examples.py](examples.py) construct the separating examples. [verify.cpp](verify.cpp) independently enumerates the types, simulates every example on the entire binary cube and checks separation. [counts.txt](counts.txt) records the totals. For widths through six the program also enumerates every reachable prefix image and every pair of matchings with all input permutations.
- [placements.py](placements.py) verifies the formula for profiles through width 18 and counts successful wire permutations through width 8. [joint.py](joint.py) combines both ends and tests known small cases. At six wires it checks all 760 proposals with one middle layer against direct enumeration. At eighteen it also recovers an ending after the seven middle layers of the reference sorter.
- [openings.py](openings.py) checks the 13-wire opening classes by enumerating their permutations and counting all extended matchings. [six.py](six.py) also checks them against [a separate generation](../five/cases.py) starting with all 568,504 possibilities for the second layer.
- [main.cpp](main.cpp) and [audit.cpp](audit.cpp) check whether a prefix can be extended by six layers. Each records the possible origins of individual output bits and deletes choices lacking a necessary partner. The programs differ in the profiles, ordering and checks for partners. They reproduce the known depth lower bounds 7, 8, 8 and 9 on 10 through 13 wires. On 18 wires both exclude six more layers after the **specific first four layers** of the 78-comparison reference and retain its actual ending after the first five. A surviving choice alone does not prove existence.
- [main.json](main.json) and [audit.json](audit.json) record 144 traces each. The replay verifies the inputs, regenerates both calculations and compares every scan with its recorded counts. These are recomputation certificates. Neither program relies on the verdict of the other.

For a trace, the fields are width, cut-image size, number of profiles, batches and verdict. Within a batch the first two fields count candidate sources and compatible profiles of a supplied positive control. Each later triple counts examined choices, remaining profiles and surviving pairs of a source and a profile. `excluded` means no profile survived. `open` includes the checked positive controls.

The constructions and historical bounds are credited in the companion paper *A minimum set of two-layer endings for sorting networks*. The example networks retain their [source license](../networks/LICENSE).
