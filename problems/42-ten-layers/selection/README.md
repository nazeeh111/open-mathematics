# Rank intervals after six layers

A signal is the value at a particular wire and time. Its rank interval contains all ranks it can attain as the input order varies. Rank 1 is smallest.

In a ten-layer sorter on at most nineteen wires, **each signal after layer six can attain at most thirteen ranks**. On at most eighteen wires, attaining thirteen forces at least one child of its next comparison to attain eight. This fixes four adjacent pairs in the final layer. These conditions allow any initial matching and do not impose a size bound.

There are three sharp results on selection alone.

- Fourteen is the smallest number of wires on which a six-layer signal can avoid both outer sets of five ranks. [Wire 8](selector14.txt) attains exactly ranks 6 through 9.
- Sixteen is the smallest number of wires admitting costs at least 7 and 6 for zeroes and ones respectively. The first two layers must be perfect matchings. Every comparison in layer two joins two minima or two maxima. Every component is a cycle on four or eight wires. All three openings work. See [four four-cycles](opening192.txt), [two four-cycles and an eight-cycle](opening193.txt) and [two eight-cycles](opening223.txt). In each case wire 10 attains exactly ranks 7 through 11.
- On eighteen wires a six-layer signal confined to ranks 5 through 14 must attain at least seven different ranks. [Wire 10](selector18.txt) attains ranks 6 through 12.

All five files specify one matching per line in one-based indices. The constructions produce a single signal with the required ranks. Sorting all eighteen inputs in ten layers remains open.

For a signal with costs 7 and 6 in either order on eighteen wires with a perfect first matching, there is also a constraint on the minimum certificates. Either all inputs occur among the minimum certificates of one value, or there is an isolated first pair and the remaining opening has one of the three forms above.

## Clean replay

Run this from the parent problem directory or the root of the unpacked replay archive.

~~~sh
python3 -B selection/replay.py
~~~

Use Python 3.10 or later and a C++17 compiler with the population count and trailing zero builtins of GCC or Clang. Set `CXX` to select the compiler. The replay uses the standard libraries and has no network dependency. The parent files `check.py`, `projections.py` and the reference matchings under `networks/` are in the archive.

The full enumeration is CPU intensive. To keep checkpoints on a long run, supply an initially empty directory. Run the same command again to continue.

~~~sh
python3 -B selection/replay.py --resume .selection-work --jobs 4
~~~

The optional `--jobs` argument selects the number of concurrent census workers. The default is one. The optional directory stores six-case shards keyed by the census source, the generator and the transcript. The program compares each reused shard with the expected output and reports the number reused. Omit `--resume` for an independent recomputation from scratch. A failure or interruption leaves the corresponding test unresolved.

## Independent graph check

The optional command below recomputes the entire mask certificate by a second method. The default uses one worker. Add `--jobs 2` for two concurrent workers. Each worker stores a graph of the fourth-layer columns in memory. To resume after interruption, use the same directory again. Omit the directory option to recompute everything.

~~~sh
python3 -B selection/graph.py --resume .graph-work
~~~

[The driver](graph.py) tests the graph search against 15 direct truth-table calculations on five through nine wires. It compares every field of each record in `masks.xz`, including the count of small masks and both members of each unordered pair. The two programs use the same opening generator and the same reduction to products and unions. The main replay separately checks opening coverage and restores the actual wires.

[The graph enumeration](graph.cpp) simulates the opening on both full test levels. For each fourth-layer column let $A$ be its zeroes on the high level and $B$ its ones on the low level. A column with empty $A$ is ready. The products are the intersections, allowing repetition, of inclusion-minimal ready $B$ sets. A tree of products tests whether any product is disjoint from another product or from a mask on a graph edge. Either event would contradict the certificate.

The graph has one vertex for each unready column. Two vertices are adjacent when their $A$ sets are disjoint. The mask on their edge is the union of their $B$ sets. For two edges $(i,u)$ and $(j,k)$ with disjoint masks, choose $i$ greatest among the four endpoint indices. The vertices $j,k$ must both avoid $B_i$ on the low level. At least one of them has an $A$ set covering at most half the high level, so take that one as $j$. For every such $j$ the program scans its eligible neighbours $k$, then tests every neighbour $u$ of $i$ up to index $i$. This includes repeated endpoints. It stores the resulting unordered pairs of masks once each. The small-mask count has no role in this search.

## What is verified

1. [Controls](controls.py) compare 4,000 rank intervals with direct tests on permutations, compare small companion decisions with full matchings and check positive cases at widths 8 and 10. The five selection witnesses are checked on the entire binary cube twice. The scalar checker verifies the listed depth and size examples for 18 wires and both reference sorters for 17 wires. Endpoint tests include all 1,000 three-layer schedules on four wires and two one-sided insertion searches on one fixed 17-wire reference.
2. [Opening generation](openings.py) gives 212, 136 and 494 oriented two-layer diagrams on 13, 14 and 15 wires. The [independent coverage check](cover.cpp) enumerates all partial second matchings with an adjacent first matching, including repeats, then tests the reduction conditions and compares the diagrams up to isomorphism.
3. [The two-level search](census.cpp) regenerates every entry of [the mask certificate](masks.xz). The replay measures all level sizes before computing the masks. Two levels have 263 words, on openings 15.288 and 15.395. Each mask uses five 64-bit words. A separate full-cube simulation checks these large cases. It allows subexpressions to be reused. At six layers a candidate minimum needs two operands that are one on every word with five zeroes and are never both one on a word with five ones. Exactly 1,856 unordered disjoint pairs of masks survive. The program also checks that none involves a product from the dominance reduction.
4. [Reconstruction](signals.py) restores the actual gate choices for these pairs. It retains all required idles and every compatible history, including comparisons inactive on the two tested levels. There are eight histories on fourteen wires and 2,506 on fifteen. The [joint tests](joint.py) use all binary words after the opening and regenerate [the history certificate](histories.xz). A proposed signal needs an earlier companion. With fifteen free inputs the 10,500 possibilities must also allow a second partner one layer later. The tests use monotonicity across three assignments of the same three pinned inputs. No possibility passes.
5. [A second implementation](audit.cpp) takes the reconstructed histories of the six-layer signal as input. It completes every free position in rows three and four by explicit recursion over matchings and checks all fifth-layer candidates, including the partners left by prescribed gates. It tests the later requirement for every surviving completion and independently checks the number of distinct companion histories. The check uses the six-layer histories from step 4. It tests 2,258,896 completions and 43,488 instances of the later partner condition before erasing irrelevant decisions.
6. [The deletion test](sixteen.py) checks 323 reduced diagrams on sixteen inputs. The independent traversal in [cover.cpp](cover.cpp) also visits 1,603 distinct diagrams before completing the second matching, with a perfect first layer and repetitions erased. It checks all eight deletions of each polarity. Nine diagrams survive one polarity and none the other. Six of the nine omit one or more comparisons between minima in four-cycles. Restoring all but one omitted comparison reduces to two cases. For each relevant history the program produces an input preventing the signal from having the required ranks. The [scalar checker](pins.cpp) verifies the backward trace, the two input settings and all replacements at required idles, using the [2,422 obstruction words](pins.xz).

These are finite enumerations in ordinary programs. No proof assistant or SAT solver is required. The supplied certificates concern the rank and selection assertions. They do not exclude all ten-layer sorters or all continuations of any of the 411 opening classes on eighteen wires.

## Certificate formats

Decompress the three certificates with the Python standard `lzma` module or `xz -dc`. Opening labels have the form `width.index`, with the zero-based index in the sorted list at that width from `openings.cases()` and `sixteen.schedule()`. The two-layer generator uses one bit per first edge in traversal order, with 0 entering the smaller port. The letters C, H and S distinguish cycles, paths starting at the unmatched first-layer port and paths with both ends unused in layer two.

- In `masks.xz` a line begins with `row`, the opening label, the two test-level sizes in decreasing weight order, the number of distinct fourth-layer columns, the number of minimal ready masks, the number of small masks and the pair count. Each following `pair` line contains two binary strings. Number the distinct two-layer outputs with five ones in increasing integer order, wire 1 in bit 0. The rightmost character of a string refers to output number 0.
- In `histories.xz` a group begins with the label and the counts of pairs, masks, factorizations, physical fifth-layer arms, sixth-layer histories and the two types of companion. Each remaining line in the group gives the one-based signal position, the partial matching string for layers three through six and the companion counts for that history. Each row lists its partners in wire order, with A denoting wire 1, a self-address denoting an idle, and a hyphen denoting an undecided port.
- In `pins.xz` each group starts with the sixteen-wire opening, the fifteen-wire opening after deletion and the number of histories. Each subsequent line gives a sixteen-bit input in decimal with wire 1 in bit 0. The inputs correspond, in order, to the indicated group of `histories.xz`.

## Credit and scope

The opening grammar follows Bundala, Codish, Cruz-Filipe, Schneider-Kamp and Závodný. The reference networks in the parent directory are distributed under the [SorterHunter license](../networks/LICENSE). The 17-wire lower bound of Ehlers and Müller and the 18-wire upper bound of Al-Haj Baddar and Batcher are prior results. The latter is reproduced here with Bert Dobbelaere’s 78-comparison witness. The 73-comparison reference on seventeen wires was contributed by Doğaç Eldenk.
