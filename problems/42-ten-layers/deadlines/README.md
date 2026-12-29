# When can a sorting network use a median?

Suppose a wire must hold the median of nine values at one fixed time, for every input. Each value can be a different nonconstant monotone function of its own group of input bits. No input belongs to two groups.

On **17 or 18 wires**, sorting while carrying such a median needs **at least eleven layers**. This is attained on each width by choosing suitable groups. For example, pair the eighteen inputs and take the smaller key from each pair. In the [eighteen-wire example](../networks/pairwise18.txt), wire 9 holds the median of these nine minima after layer 8. The last three layers finish the sort. A ten-layer solution to the unrestricted problem could avoid every median of this kind.

## Why one more comparison layer matters

![Four comparisons would have to read the same two values twice.](signals.svg)

At the left of the picture are six bits, named a through f. On the right are the sets of bits equal to one in eleven test words. An expression of depth three must produce zero in the first group of tests and one in the second. With free reuse of values, the expression in the picture works. Each of the four first gates combines two inputs. The square gates compute minima and the round gates compute maxima.

The figure shows the unique reduced expression, up to the order of arguments. The first gates require the pairs **ab**, **cd**, **be** and **af**. Both a and b would need two different partners in the same layer. A matching cannot do that. The eleven tests appear in all 19 remaining cases of a nine-input selection problem. The [coordinate maps](examples.txt) identify the six bits in each case.

## What is proved

A comparison layer consists of disjoint pairs, with smaller output at the smaller wire index. All pairs and idle sites are allowed. In a free level one may instead take any number of binary minima and maxima and read a value any number of times.

| Task on nine inputs | Result |
| --- | --- |
| One matching, then five free levels | No median |
| Seven levels, first two to four are matchings | Two comparisons in the first matching are necessary and sufficient |
| Seven levels, first five to seven are matchings | Three comparisons in the first matching are necessary and sufficient |

For the second row the remaining levels are free. The [three-gate first layer](../networks/three-first.txt) gives the upper bound in the third row. The previously known seven-layer depth of a nine-wire comparator selector and its first-layer restriction were proved by clausal certificates in [the earlier paper](https://github.com/nazeeh111/open-mathematics/blob/f38b6f9518d238fa280ec1c8575ef08add473d28/problems/42-ten-layers/paper.pdf). The calculations here also cover selection with free levels at the end.

A separate result gives the minimum depth when all the ordered pair minima must occur, possibly at different times. For a sorter on m wires let the last time used by wire i be r(i), counting an untouched wire as zero. Minimize the maximum of r(i) plus the number of doublings needed to reach i from one. Call this minimum J(m). The required depth for 2m wires, with a choice of pairing, is exactly 1 + J(m).

| Pairs | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| J(m) | 0 | 2 | 4 | 5 | 7 | 7 | 9 | 9 | 10 | 10 |
| Depth with ordered pair minima | 1 | 3 | 5 | 6 | 8 | 8 | 10 | 10 | 11 | 11 |

## Fresh check

Use Python 3.10 or later and a C++17 compiler with the bit operations of GCC or Clang. The default compiler is `c++`. Set `CXX` to choose another. No extra packages, solver, network access or other project files are needed inside the extracted replay archive. Start at its root or in the problem directory.

~~~sh
python3 -B deadlines/replay.py
~~~

The full check compiles six short programs, repeats the finite searches and checks the stored transcripts. It also checks the stated intermediate signals and every binary input to each construction. The closure calculation uses a bit per subset of at most 30 tests. Its largest bit vector is 128 MiB. Temporary executables are removed on exit.

For a shorter run, use `--mode examples` for examples, the opening reduction, the eleven tests, their embeddings and the small ranks, or `--mode primary` to include all primary proofs. To resume a long run repeat the same command with the same checkpoint file.

~~~sh
python3 -B deadlines/replay.py --state median.progress
~~~

A resume checks the task order, mode and fingerprints of the inputs. It trusts older entries and repeats the last completed task. Omit `--state` to verify from scratch. To check just the original wire order of the larger examples with a separate scalar simulator, run the following commands.

~~~sh
python3 -B check.py 17 11 deadlines/seventeen.txt
python3 -B check.py 18 11 networks/pairwise18.txt
~~~

## How to read the records

* [one.txt](one.txt) records the two middle levels after a matching of four pairs. Each `case` line gives a representative error mask, its weight, the number of normalized pairs producing it, its orbit size, the number of eligible partners for the next test and the minimum remaining error. Each `hole` line gives a labelled mask and its minimum. [expression.cpp](expression.cpp) and [sumcheck.cpp](sumcheck.cpp) must agree on all 362 masks and minima.
* [two.txt](two.txt) records small rank tests and the checks after one pair and a second matching. [reuse.cpp](reuse.cpp) tries the smaller error set first. [closure.cpp](closure.cpp) marks every superset of every relevant error set and tests complementary pairs. It checks both root operations in both cases.
* [cuts.txt](cuts.txt) lists the two-pair cases. Each matching is a nine-digit list of partners numbered from zero, with a fixed point for an idle site. A `case` line gives the first two layers, the sizes of the two levels and three triples of counts. Each triple gives proposed, active and retained extensions. Each `survivor` line gives the number of free levels, the rows so far and a code for the possible last gate, 1 for a minimum, 2 for a maximum and 3 for both. [layers.cpp](layers.cpp) keeps minimal error sets. [stages.cpp](stages.cpp) compresses each image afresh and checks unions of truth sets.
* [examples.txt](examples.txt) gives the constructions, the coverage counts and the 19 embeddings. An embedding lists four matchings, whether to complement the bits, the six original wire numbers in order from a through f, and whether the extra low test bc occurs. A formula uses prefix order, `&` for a minimum and `|` for a maximum. Formula inputs and all wire numbers in the network files start at one.
* [openings.py](openings.py) checks all 2,620 choices of the second layer for each starting pattern. [witnesses.py](witnesses.py) generates the mergers, checks disjointness, tests the times of the required values and compares the 18-wire construction with its stored gate list.

The two implementations share the mathematical reductions and the test specifications. They use different enumerations for the main finite obstructions. The rank, timing and merger arguments are mathematical proofs. Their examples alone do not prove necessity.

## Sources

The [median selector](selector.txt) is Bert Dobbelaere's [19-comparator, seven-layer entry](https://bertdobbelaere.github.io/median_networks.html#N9L19D7). The local sorters use [his sorting networks](https://bertdobbelaere.github.io/sorting_networks.html) and their reflections, except for the elementary small cases and the [six-wire schedule](six.txt). See the [license](../networks/LICENSE). The construction develops Ian Parberry's [pairwise sorting network](https://ianparberry.com/pubs/pairwise.pdf). The [17-wire example](seventeen.txt) is a projection of the [earlier 18-wire construction](../networks/pairwise18.txt).
