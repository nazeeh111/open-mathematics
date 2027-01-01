# 42 · Ten Layers

**Can eighteen inputs be sorted in ten parallel steps?** The minimum depth is either 10 or 11. The [eleven-layer construction](networks/18.txt) sorts all 262,144 binary inputs. No ten-layer construction or exhaustive impossibility proof is known to us.

Each layer is a fixed set of disjoint pairs of wires. Any two wires may be paired. A comparison sends the smaller value to the lower index. Wires may be idle. The final sequence must be sorted on the original wires. **Depth** counts layers and **size** counts comparisons. The [table](https://bertdobbelaere.github.io/sorting_networks.html#N18L78D11) lists 78 comparisons in 11 layers and 77 in 12. Ten layers would allow up to 90 comparisons.

![Dobbelaere’s network on eighteen wires. The eleven layers contain 9, 8, 6, 8, 8, 6, 8, 8, 6, 6 and 5 comparisons.](eleven.svg)

*Read from left to right. Each numbered column is one layer. A vertical line compares only its two dots. The smaller value goes up. The counts below the columns sum to 78.*

[Reproduce the bounds](#reproduce-the-bounds) · [Papers and small downloads](#papers-and-replay-archives) · [Full verification](#replay-from-a-clean-checkout)

## What remains open

A ten-layer sorter would give two 17-wire sorters that make **identical comparisons within wires 2 through 17, layer by layer**. The [converse](#what-two-projections-tell-us) makes this useful. Finding a compatible pair would finish the problem. Ruling out extensions of the listed 17-wire networks covers only particular choices.

| What the work establishes | Where the argument stops |
|---|---|
| The [two-layer filters](paper.pdf) form an antichain. For distinct classes, no wire permutation takes one output set into the other. Identifying a network with its reflection and complement leaves [411 openings](prefixes.txt). | Each still has unclassified continuations. The [472 clausal proofs](proofs/index.tsv) solve restricted subproblems, with different scopes. |
| A [second proof at width 17](#a-second-proof-of-the-17-wire-bound) uses changes to one outside bit. | At width 18 an explicit circuit passes all those tests and fails 44 tests with two changes. |
| If eight inputs can [pass independently through four layers](#independent-inputs-through-three-or-four-layers), the minimum depth in that class is eleven. | A ten-layer sorter must avoid that pattern. |
| If every wire can be reached from sixteen inputs after four layers, [two wiring patterns](#how-many-inputs-can-reach-one-wire) suffice up to labels and exit choices. | Both occur in eleven layers. We have no proof that an optimum must use either pattern. Imposing the analogous condition at width 10 rules out every optimum. |

**Search evidence.** The last trial began with eight correct eleven-layer networks. It moved, added and removed comparisons, keeping a changed schedule only after checking every binary input. It found no ten-layer sorter. It recovered the known depths on two deliberately delayed controls at widths 8 and 12, but missed the known optimum from a harder ten-wire start. These trials give no new lower bound.

**A reason to resume** would be a new shared interior supporting both endpoint insertions, or a proof method that can exclude an entire opening with every legal continuation. The [research plan](../../RESEARCH_PLAN.md#m42) states both tests.

## Reproduce the bounds

For the upper bound alone, download the [65 KB archive](cones-replay.zip), extract it and run the first command from its root. It includes the list of pairs and the standalone checker. Use Python 3.10 or later. Run the other three commands from this directory in the full checkout.

~~~sh
python3 -B check.py 18 11 networks/18.txt
python3 -B check.py 17 10 networks/eldenk17.txt
python3 -B check.py 17 10 networks/17.txt
python3 -B projections.py
~~~

[The 18-wire construction](networks/18.txt) uses one line per layer and one-based wire numbers. A token `i,j` with $i<j$ sends the smaller value to $i$. Wires absent from a line are idle. [The standalone checker](check.py) rejects illegal and overlapping pairs, then compares each output with the sorted input on the original wires. It checks all 262,144 binary inputs for the eleven-layer witness.

For any threshold $c$, the map $x\mapsto [x>c]$ commutes with min and max, and thus with the network. If an output pair is inverted, taking the smaller value as the threshold produces a binary inversion at the same positions. This proves that the binary test suffices for all keys in a total order.

[Ehlers and Müller, Theorems 1 and 2](https://arxiv.org/abs/1501.06946) proved $D(17)=10$. Fix a maximum on wire 18. It stays there, and a comparison with it leaves the other wire unchanged. Erasing that wire and its incident gates leaves a 17-wire sorter in at most the original depth. This gives the lower bound of ten. We use the published lower-bound computation without repeating its 609 exclusions. [Leaps in Bounds](https://leapsinbounds.org/constants/sorting-network-depth-18/) lists 10 as the literature lower bound, 5 as its separately verified Lean lower bound and 11 as its checked upper bound.

Al-Haj Baddar and Batcher [established the eleven-layer upper bound](https://doi.org/10.1142/S0129626409000092). Bert Dobbelaere supplies the particular reference networks used here. Daniel Munro recorded the [public construction certificate](https://github.com/daniel-munro/leaps-in-bounds/blob/5322d04ee2f8e7b8151d62d16b6473c26f955f8d/certificates/sorting-network-depth/sorting-network-depth-18-upper-11.yml). The numbered files from 2 through 18 and the size-oriented 16- and 18-wire examples come from [SorterHunter](https://github.com/bertdobbelaere/SorterHunter/tree/96e784d9736f0b83e18eec700bb753a74ec03fc6/Networks/Sorters) under [its MIT license](networks/LICENSE). With local clones containing the two linked revisions, the optional command below compares the gate lists with the JSON objects, the relevant entries in both HTML tables and the 17- and 18-wire Leaps certificates.

~~~sh
python3 -B sources.py /path/to/SorterHunter /path/to/leaps-in-bounds
~~~

## Papers and replay archives

Each title opens a PDF. Each source bundle contains the LaTeX for that paper. Each guide states what its small replay archive verifies and which earlier results it uses. The main paper has a separate replay for its clausal proofs.

| Paper | Source | Checks |
|---|---|---|
| [Two-layer filters and compatible projections](paper.pdf) | [TeX](paper.tex) · [Bundle](ten-layers-arxiv.zip) | [Index](proofs/index.tsv) · [Replay](#replay-from-a-clean-checkout) |
| [First encounters and the 17-wire bound](encounters/paper.pdf) | [TeX](encounters/paper.tex) · [Bundle](encounters/encounters-arxiv.zip) | [Guide](encounters/) · [ZIP](encounters-replay.zip) |
| [Independent inputs through four layers](routing/paper.pdf) | [TeX](routing/paper.tex) · [Bundle](routing/routing-arxiv.zip) | [Guide](routing/) · [ZIP](routing-replay.zip) |
| [Full input cones](cones/paper.pdf) | [TeX](cones/paper.tex) · [Bundle](cones/cones-arxiv.zip) | [Guide](cones/) · [ZIP](cones-replay.zip) |
| [Gaps in binary images](gaps/paper.pdf) | [TeX](gaps/paper.tex) · [Bundle](gaps/gaps-arxiv.zip) | [Guide](gaps/) · [ZIP](gaps-replay.zip) |
| [Rank intervals after six layers](selection/paper.pdf) | [TeX](selection/paper.tex) · [Bundle](selection/selection-arxiv.zip) | [Guide](selection/) · [ZIP](selection-replay.zip) |
| [Early merging and three colours](blocks/paper.pdf) | [TeX](blocks/paper.tex) · [Bundle](blocks/blocks-arxiv.zip) | [Guide](blocks/) · [ZIP](blocks-replay.zip) |
| [Depth bounds for intermediate medians](deadlines/paper.pdf) | [TeX](deadlines/paper.tex) · [Bundle](deadlines/deadlines-arxiv.zip) | [Guide](deadlines/) · [ZIP](deadlines-replay.zip) |
| [Short obstructions for two more layers](boundaries/paper.pdf) | [TeX](boundaries/paper.tex) · [Bundle](boundaries/boundaries-arxiv.zip) | [Guide](boundaries/) · [ZIP](boundaries-replay.zip) · [Lean](boundaries-lean.zip) · [CNF](boundaries-cnf.zip) |
| [Sharp test sets for two layers](tests/paper.pdf) | [TeX](tests/paper.tex) · [Bundle](tests/tests-arxiv.zip) | [Guide](tests/) · [ZIP](tests-replay.zip) |
| [Minimum families of endings](endings/paper.pdf) | [TeX](endings/paper.tex) · [Bundle](endings/endings-arxiv.zip) | [Guide](endings/) · [ZIP](endings-replay.zip) |
| [Paired changes and rank intervals](incidence/paper.pdf) | [TeX](incidence/paper.tex) · [Bundle](incidence/incidence-arxiv.zip) | [Guide](incidence/) · [ZIP](incidence-replay.zip) |
| [Completing the last five layers](five/paper.pdf) | [TeX](five/paper.tex) · [Bundle](five/five-arxiv.zip) | [Guide](five/) · [ZIP](five-replay.zip) |
| [Limits of linear tests](ports/paper.pdf) | [TeX](ports/paper.tex) · [Bundle](ports/ports-arxiv.zip) | [Guide](ports/) · [ZIP](ports-replay.zip) |
| [Recovering layers from observations](levels/paper.pdf) | [TeX](levels/paper.tex) · [Bundle](levels/levels-arxiv.zip) | [Guide](levels/) · [ZIP](levels-replay.zip) |

[Three-input example](tests/#a-proof-in-three-inputs) · [Standalone illustrated guide](tests/reading.html) · [Resume a search](#resume-the-search)

## A second proof of the 17-wire bound

The [first-encounter paper](encounters/paper.pdf) gives another proof of the known bounds at widths 11, 13 and 17. It also explains the extra difficulty at 18. Its [standalone calculation](encounters/) uses two enumerators, compact branch certificates and no SAT solver. Run it separately from the main replay. To skip the large clausal archives, download and extract [encounters-replay.zip](encounters-replay.zip). Run the following command in the extracted directory or here in a checkout.

~~~sh
python3 -B encounters/replay.py
~~~

After the first two layers of a hypothetical nine-layer sorter on 17 wires, nine middle wires would have to sort arbitrary inputs in seven layers. Each of eight exterior wires would also have to work when changed alone, with its two neighbours constrained. The calculation considers all 300 openings needed for the active middle circuits. Even when changes on different inputs are allowed extra freedom, none of the 7,836 circuits can serve six exterior wires. This argument uses no catalogue of 17-wire sorters.

At width 18 and depth ten, eight layers are available after the first two. A [ten-layer example](encounters/exterior18.txt) passes the basic test and every single exterior change. It fails on 44 words at the cut with two exterior changes and on 7,363 binary inputs overall. Thus passing every single change is insufficient.

The [two-layer image calculation](encounters/fibres.cpp) fixes the nine middle bits and describes the possible simultaneous exterior changes as independent choices on paths. Across all 2,410 alternating colourings of the 411 listed openings, simulation gives 14,898,576 distinct words when counted separately by colouring. Of these, 11,529,606 are fixed by both opening layers. In 2,004 colourings restricting the search to the latter words would omit tests.

## Independent inputs through three or four layers

Choose any ten inputs and set each to zero or one. A free variable compared with zero leaves on the larger wire, and one compared with one leaves on the smaller wire. If the other eight inputs can pass through four layers this way without any two of them meeting, the minimum sorting depth in this class is **eleven**. The [proof](routing/paper.pdf) covers all matchings, including idle wires. The [attaining example](routing/example.txt) uses 84 comparisons and has a perfect first matching. Its comparison graph is connected by layer four.

One practical test for a proposed prefix uses binary inputs alone. Start with any word. Raise each of its zeroes separately and record which output position after layer four changes. Finding eight distinct positions rules out a six-layer continuation. A prefix passing this test may still fail to extend.

There is a second restriction when the first matching is perfect. If nine inputs pass independently through three layers, the minimum depth is also **eleven**. The [new construction](routing/third/nine.txt) uses 90 comparisons. With the first three inputs fixed low and the last six high, inputs 4 through 12 pass unchanged. This network cannot route eight through four layers. The 84-comparison network cannot route nine through three. The two tests therefore rule out different cases.

The [three-layer test](routing/third/formula.py) uses one Boolean variable per first pair. Comparing the idle inputs of any incomplete first matching before the network makes the first layer perfect without increasing the depth. Apply both restrictions to the resulting schedule.

The [small archive](routing-replay.zip) contains both calculations, the certificates, the independent checks and both witnesses. From the extracted folder or here run

~~~sh
python3 -B routing/replay.py
~~~

The four-layer replay checks 761 active six-layer circuits on eight unrestricted inputs and 3,744 active extensions on ten positions. The last forest closes all 12,192 cases remaining for this restriction. The [witness check](routing/witness.py) tests all 262,144 inputs and the map of all 256 free assignments. In a checkout the separate scalar check is `python3 -B check.py 18 11 routing/example.txt`.

The [three-layer replay](routing/third/) enumerates 7,836 active circuits on nine wires in seven layers, using two methods. Only 128 circuits retain any of the 3,766 multisets of possible contacts. The checker verifies 15,246 obstructions by propagating all permitted changes forward and accounts for every assignment of the nine initial partners. The [new witness check](routing/third/attain.py) tests all 262,144 inputs, all 512 free assignments and the separation claims.

## What three groups can tell us

A merger can use a wire as soon as that wire has finished its last local comparison. Other wires of the same block can still be sorting. Allowing this early start, the minimum depth over divisions into two nonempty blocks is eleven. The same holds over divisions into three blocks. The [first figure](blocks/paper.pdf) shows how an early comparison works on twelve wires. The [18-wire example](blocks/eighteen.txt) starts merging in layer four.

A different test uses three colours. Choose one colour for each input. At every comparison send the smaller colour to the smaller wire number. If at most one comparison sees equal colours during the first five layers, that opening cannot be completed in ten layers. This applies even to the [example](blocks/one.txt) with 45 distinct pairs and independent-input counts of 9, 9, 8, 7 and 6.

There is also a sharp result for longer openings. Suppose some colouring gives unequal colours at every comparison before the last five layers. Then the minimum depth is thirteen. The [attaining sorter](blocks/strict.txt) has eight such layers, followed by five more. Both results concern restricted networks.

Run the [standalone archive](blocks-replay.zip) or use the problem directory. The last command tests the single example. It also accepts another file containing at least five layers.

~~~sh
python3 -B blocks/replay.py
python3 -B check.py 18 11 blocks/eighteen.txt
python3 -B check.py 18 13 blocks/strict.txt
python3 -B blocks/colours.py blocks/one.txt
~~~

## Ranks after six layers

A signal is the value on one wire at a specified time. Its attainable ranks form a consecutive interval. Its endpoints can be computed from binary inputs by counting the fewest zeroes that can make the signal zero and the fewest ones that can make it one.

In any ten-layer sorter on at most nineteen inputs, **a signal after layer six attains at most thirteen ranks**. Four remaining layers give an elementary bound of sixteen. The [rank paper](selection/paper.pdf) improves this by considering what other signals must be available to compare with the given one. On eighteen inputs, if a wire attains thirteen ranks, at least one output of its next comparison must attain eight. That interval of eight determines four pairs of the last matching.

A separate lower bound applies even without a sorting continuation. A signal on eighteen wires confined to ranks 5 through 14 must attain at least seven distinct ranks. [Wire 10 of this six-layer example](selection/selector18.txt) attains ranks 6 through 12. The example demonstrates selection of one value. The complete sorting problem remains open.

The [replay guide](selection/) describes the finite selection tests on thirteen through sixteen wires, including coverage before symmetry reduction. The [standalone archive](selection-replay.zip) contains the three compressed certificates, checkers, reference networks and dependencies. From this problem directory or the root of the extracted archive, run

~~~sh
python3 -B selection/replay.py
~~~

For a resumable run, add `--resume .selection-work`. The option `--jobs 4` lets four census calculations run concurrently. The replay uses Python 3.10 or later and a C++17 compiler. Each completed batch is checked against the transcript. Only a full recomputation verifies all of the mask enumeration.

An optional [second checker](selection/#independent-graph-check) builds a graph of fourth-layer columns. It compares all 842 records and all 1,856 unordered pairs in the mask certificate. The two methods share the opening generator and the reduction to masks. The main replay checks the coverage of openings and the later steps of the proof.

~~~sh
python3 -B selection/graph.py --resume .graph-work
~~~

## How many inputs can reach one wire?

![The two possibilities when all fourth-layer wires have sixteen input ancestors](cones/cover.svg)

A comparison gives both its outputs the union of the two incoming sets of ancestors. If every wire on eighteen inputs reaches the largest possible count of sixteen after layer four, there are just two ways of connecting the gates, up to labels and exit choices. In the figure, each dot is one comparison. Each dot sends one output straight and the other forward by the indicated step modulo nine. Both patterns admit eleven-layer sorters. Neither has been proved to need eleven.

The [paper](cones/paper.pdf) classifies these patterns for a family of widths, counts the binary maps and shows how to recover the wiring from signs of pair correlations. At width ten the analogous restriction raises the minimum depth from seven to eight. A [seven-layer sorter](cones/eight10.txt) has eight full cones after layer three, the largest possible number at that depth. The [archive](cones-replay.zip) includes all 68 ten-wire proof trees and a separate checker.

~~~sh
python3 -B cones/replay.py
python3 -B check.py 18 11 cones/order124.txt
python3 -B check.py 18 11 cones/order142.txt
~~~

## How far apart can two consecutive outputs be?

![Two binary outputs have the same four outside bits but differ at all fourteen middle positions.](gaps/cover.svg)

After layer five of the [83-comparison sorter](gaps/gap18.txt) there are 346 possible words. Fix the grey positions as shown. Only these two words remain. Any word between them would have to agree on the grey positions, so there is none.

The [illustrated proof](gaps/paper.pdf) gives the largest such gap for every width and number of remaining layers. On eighteen wires a gap of fourteen at any cut forces a total depth of at least eleven. This rules out that pattern in a ten-layer search. It leaves open the networks with smaller gaps. The [small replay archive](gaps-replay.zip) checks the example, all its cut sizes and the two seventeen-wire projections. The [guide](gaps/) explains the earlier result used in the proof.

~~~sh
python3 -B gaps/replay.py
python3 -B check.py 18 11 gaps/gap18.txt
~~~

## Can three more layers finish the job?

![Two four-wire diagrams. Ranks 1 and 2 share a comparison on the left. They enter different comparisons on the right.](incidence/incidence.svg)

Both diagrams give each rank a path to the right position. On the left, ranks 1 and 2 must travel through the same comparison, which can send only one of them to the top pair. The [paper](incidence/paper.pdf) proves when to check for this conflict and gives an exact three-layer test with 115 Boolean variables on eighteen wires.

Choose two binary inputs whose sets of zeros are nested and differ by one or two positions. For a given ending with an adjacent last layer, ask whether the bits they produce on a few wires could occur on a nested pair the ending sorts. Check every such pair and every choice of the observed wires. On eighteen wires the sharp numbers of sites to observe at once are 2, 4, 8 and 9 with three, four, five and six layers left. [See the table and examples](incidence/#how-much-does-linking-the-words-save).

The [archive](incidence-replay.zip) contains a direct check of the counting argument for the nine-wire lower bound, short refutations at seven wires, and a different ending after the first eight layers of Dobbelaere’s 78-comparison example. Both eleven-layer networks sort all 262,144 inputs. From the extracted directory or here run

~~~sh
python3 -B incidence/replay.py
python3 -B incidence/finish.py 18 networks/18.txt --layers 8
python3 -B check.py 18 11 incidence/assembled18.txt
~~~

## What can we learn from balanced inputs?

![Two four-wire tests showing which pair exchanged](levels/signals.svg)

If a layer sends `1100` to `0011`, there are two ways to pair the lost ones with the gained ones. A second observation breaks the tie. [Follow the two tests](levels/#read-one-layer).

On eighteen wires a balanced input has nine zeros. Record every wire after every layer. When the first matching is the nine adjacent pairs, between 961 and 1,104 balanced inputs are needed in the worst case to recover every comparison that can exchange in the first four layers. Through layer five the exact minimum is 18,646 even when the inputs may be unbalanced. [Read the proof](levels/paper.pdf) or inspect the [1,104 probes](levels/balanced.txt).

The balanced history of [the eleven-layer example](networks/18.txt) identifies 60 of its 78 comparisons. On the input with a single one on wire 1, the 60 comparisons alone leave that one on wire 16. The reference finishes its trip to wire 18 in layer five. A [different reconstruction](levels/rebuilt18.txt) finishes it in layer eleven. Both networks sort every input. This experiment leaves the depth-ten question open.

The [standalone archive](levels-replay.zip) includes two independent small enumerations and the reference lists. From the extracted directory or here, run

~~~sh
python3 -B levels/replay.py
~~~

## How many endings suffice?

![One six-bit input passing through five comparison layers](endings/six.svg)

The middle layer leaves the word `010101`. Only wires 2 and 5 disagree with the sorted word `000111`. The final comparisons stay on their own sides of the middle. The preceding layer must therefore compare 2 with 5. [Work through the example](endings/#follow-one-input) or see the proof in the [paper](endings/paper.pdf).

On 18 wires, 945 fixed endings of two layers suffice for every prefix that admits such a completion. Each can be connected to the prefix by a permutation. A different example forces each entry, so no shorter list suffices. Allowing reflection and complementation brings the minimum to 489. If the earlier of the last two matchings can be chosen within prescribed boundaries, 269 profiles suffice and are necessary. These minima allow prefixes of any depth.

The classification gives 88,842 cases when two opening layers and a final profile are chosen together up to symmetry. Each leaves six matchings to find. A separate test with six layers remaining rules out every ten-layer sorter beginning with the first four layers of [the eleven-layer example](networks/18.txt). Other openings remain possible.

The [archive](endings-replay.zip) includes the source, traces and reference networks. Run the first command for a fresh check, or the second to check the ending lists alone. The [guide](endings/#replay) explains how to resume the longer calculation.

~~~sh
python3 -B endings/replay.py
python3 -B endings/replay.py --part library
~~~

## Checking the last two layers

The [obstruction paper](boundaries/paper.pdf) proves that a prefix on $n$ wires has either a two-layer completion or an obstruction of at most $n+21$ binary inputs. The lower examples show that the leading coefficient is sharp. A negative certificate consists of at most $n+3$ squares of cut words. Each square gives a choice between an earlier comparison and a specified final comparison. Any pair of layers sorting the four words must respect that choice, even if its last layer contains long comparisons.

The [query procedure](boundaries/learn.py) finds an ending or a certificate with at most $2n+1$ calls to a sorting verifier. [Conditions on other prefixes](boundaries/conditions.py) use at most $n+1$ tests, each reading one or two bits at the cut on a single input. With eighteen wires the [ending formula](boundaries/windows.py) needs 50 Boolean variables in addition to the prefix. Neither bound limits the number of comparisons.

[One example](boundaries/eighteen.txt) has 78 comparisons in eleven layers and deliberately leaves 38 words. A smallest obstruction has fourteen words. The [reference sorter](networks/18.txt) with the same dimensions sorts all inputs. In the [marked example](boundaries/marked.txt), each projection to seventeen wires can be completed separately. Four bit tests already rule out a common completion for every prefix satisfying them.

Run the following commands in a checkout or use each command at the root of its own extracted archive. The [main replay](boundaries-replay.zip) and the [six solved widths](boundaries-cnf.zip) use Python 3.10 or later. The [formal proofs](boundaries-lean.zip) also require Lean 4.19.0.

~~~sh
python3 -B boundaries/replay.py
python3 -B boundaries/verification/replay.py
python3 -B boundaries/lean/replay.py
~~~

The first command checks all 19,968 prefix images at widths two through six and tests three-layer formulas through width five. The second regenerates the formulas for widths five through ten and checks the LRAT refutations. The third checks the local square rule, implication paths and both concrete failures. The [scope of the formal proof](boundaries/lean/) is narrower than that of the paper. A separate [resumable construction search](trials/) includes a checked population and its input schedules.

## How many tests are really needed?

The [illustrated paper](tests/paper.pdf) gives sharp worst-case bounds for **any fixed opening**, without a depth restriction on that opening. The tests may depend on the opening.

| Two layers remain on 18 wires | Worst-case minimum | Reference example |
|---|---:|---|
| No ending works | 17 inputs prove failure | 3 after layer 8 |
| Some ending works | 21 inputs identify every incorrect ending | 10 after layer 9 |

The example refers to the [78-comparison network](networks/18.txt). After nine layers the image contains 16 nonsorted words. Of their 65,536 subsets, exactly 1,982 suffice to test all possible endings. There are 88 smallest sets, each with 10 words. If the set must be unchanged by reversing all wires and exchanging zero and one, the minimum rises to 11.

Run the [offline checks](tests-replay.zip) with Python 3.10 or later. The [separate checker](tests/reference.py) replays the numerical certificate without using the solver.

~~~sh
python3 -B tests/replay.py
python3 -B tests/reference.py
~~~

## Why linear equalities alone cannot settle the depth

Imagine a table with one column for every binary input and one row for every possible output. A network puts a single 1 in each column, at its actual output. On 18 wires, adding and subtracting tables of **five-layer** networks can already give the exact sorting table. Subtraction lets errors from different networks cancel. An actual sorter has to get every column right with the same gates.

The [proof](ports/paper.pdf) gives the exact threshold $\lceil\log_2 n\rceil$ for every width. It also explains how to count all the inputs that a choice of the first and last layers will sort. A [separate test](ports/profiles.py) finds a path that certifies when a word cannot appear after two proposed opening matchings.

Run the following command here or at the root of the extracted [offline archive](ports-replay.zip).

~~~sh
python3 -B ports/replay.py
~~~

The replay checks the signed sums on all inputs through six wires, compares the algorithms with direct enumeration and verifies lower bounds on five through ten wires. At eighteen wires the paper counts 399,568 independent scores when the first matching and the last two layers vary in the stated form. This count gives no exclusion of a ten-layer sorter.

## Finding five more layers

The [paper on five remaining layers](five/paper.pdf) asks which binary inputs suffice to test every possible ending. With two layers left on 18 wires, the procedure needs at most 27 inputs. If a completion exists, the procedure uses at most 26, and there are examples where it selects all 26. Other choices of tests can be smaller.

With five layers left, the [solver](five/) works out how each wire could receive its value in the first three. It lists the inputs that put a wrong bit on that wire for each number of zeroes. When the final layer skips a boundary, the preceding layer must pair identical error lists on opposite sides of it. A missing partner can rule out a choice without trying every ending.

[Download the replay](five-replay.zip) and run from its extracted directory, or run here. The requirements are Python 3.10 or later and a C++17 compiler.

~~~sh
python3 -B five/replay.py
python3 -B five/solve.py 18 networks/18.txt --layers 6
python3 -B check.py 18 11 five/eleven.txt
~~~

The replay recovers known lower bounds on 7 through 12 wires. The second command keeps six initial layers of the [reference network](networks/18.txt) and finds a new ending. The last command checks the [stored result](five/eleven.txt) with a separate simulator. Both networks sort all 262,144 inputs in eleven layers. The original uses 78 comparisons and the reconstruction uses 82.

## What two projections tell us

**Exact criterion.** A ten-layer sorter on eighteen wires exists if and only if there are ten-layer sorters on wires $2,\ldots,18$ and $1,\ldots,17$ with the following properties.

1. In each layer their comparisons wholly within $2,\ldots,17$ are identical. Their signals may differ.
2. In layer one these sixteen wires form eight pairs. The remaining wire of each sorter is idle.
3. If both outside wires are used in the same later layer, they have different partners.

**From eighteen to seventeen.** Complete the first matching by pairing its idle wires. Those comparisons could run before the sorter, which sorts every input. Move one marked pair to $(1,18)$ by input relabeling. When this reverses a comparison, exchange the two labels downstream so the smaller value still goes to the lower index. This can leave only a fixed permutation of the outputs. Every ascending comparison fixes a strictly increasing input, so that permutation is the identity. Later repeats of $(1,18)$ do nothing since wire 1 can only decrease and wire 18 can only increase. Erase them. Pin a minimum on wire 1 and delete it. Separately pin a maximum on wire 18 and delete it. Both results sort and satisfy the three conditions.

**From seventeen to eighteen.** Keep one copy of each interior comparison and add the two schedules of outside contacts. Insert $(1,18)$ in layer one. Each layer is a matching because a contact uses a free interior wire and simultaneous contacts use different partners. On binary inputs that comparison leaves either a zero on wire 1 or a one on wire 18. The corresponding endpoint stays fixed and all comparisons involving it leave the other value unchanged. The surviving endpoint was idle in its projected first layer, so its new value can serve as its input to that sorter. Hence the remaining wires sort. Thresholding proves the result for arbitrary keys.

**Why the mark matters.** On four wires use $(1,2),(3,4)$ in the first and third layers and $(2,3)$ in the middle. Both endpoint deletions sort three inputs. But $1100$ becomes $1010$ and then $0101$, which is unsorted. The marked first comparison is essential to the converse.

[The projection checks](projections.py) include controls at solved widths, exhaustive tests on four wires and both insertions into the fixed 17-wire reference. No assumption of an exhaustive catalogue of optimal 17-wire networks enters these tests.

### Four layers of the two listed constructions

Take the first four timed layers of the [77-comparator sorter](networks/size18.txt) or the [78-comparator sorter](networks/18.txt). For the former, pin input 17 high. For the latter, pin input 9 high. Follow the maximum to the higher output of each comparison and bypass its path. With the remaining labels untangled, the first four layers on 17 wires have 1,512 and 904 binary outputs, respectively. The [two refutations](listed.py) exclude every six-layer continuation of these projected openings. This also excludes a ten-layer completion of the original openings. The minimum depths with four layers fixed are 11 or 12 for the 77-comparator opening and exactly 11 for the 78-comparator opening.

[Henry Chan Jung, Informatica 086](https://www.transoperability.com/research/086/) previously reported exclusions at five and six fixed layers of the 78-comparator network, along with size results. We checked the scope of that public abstract. The four-layer proofs here were generated and verified separately.

### When only one layer remains

Fix a nine-layer prefix with a full first matching. For **every** first pair, pin a minimum at one input and then, in a separate test, a maximum. After each deletion ask if one layer can finish the projected 17-wire prefix. [All 18 tests together are necessary and sufficient](pinlast.py), even with independently chosen last matchings.

With a pair passing both tests placed at the endpoints, any 16 passing tests allow a last layer with at most two failing binary inputs. With 17 passes the bound is one. These counts are for those marked labels. At width 18 the bounds are sharp for prefixes of unrestricted depth. The examples have 25 and 26 layers, so they give no depth-ten upper bound.

### When two layers remain

A column is good if it never changes from zero to one between two inputs with increasing numbers of zeroes. Join two wires if their minimum and maximum columns are both good. A good wire may stay idle. A two-layer completion exists exactly when a single matching of these edges covers every wire that is not good. At even width the edge and idle choices are precisely the intersection of the corresponding choices under individual extreme pins, with wire labels tracked.

[Independent successes can fail to agree](pinpair.py) at every even width from six on. The [18-wire example](networks/pinpairs18.txt) has 27 initial layers followed by three repair layers. Its 25 cut words have no common two-layer repair. Each of 36 separate restrictions permits one. This example leaves the eight-layer opening question undecided.

## When a median rules out ten layers

Pair the eighteen inputs and take the smaller member of each pair. The median of the nine smaller members can finish anywhere from position 5 through position 9. Even after it is known, a sorter needs three more layers to reach all five positions. The [paper](deadlines/paper.pdf) shows why computing this median takes at least eight layers, even if the network starts with a different matching. The [attaining example](networks/pairwise18.txt) carries it on wire 9 after eight layers and sorts in eleven.

More generally, select nine disjoint groups and a nonconstant monotone function of each group. On seventeen or eighteen wires a ten-layer sorter cannot carry their median on any fixed wire at any fixed time. This argument leaves all 411 opening representatives with unclassified continuations.

![Why two bits cannot supply four simultaneous comparisons](deadlines/signals.svg)

In the [six-bit example](deadlines/#why-one-more-comparison-layer-matters), each large dot means one. A formula can use both a and b twice. A comparison layer cannot give either of them two different partners. The same eleven tests occur in every one of the nineteen remaining cases in the proof about nine-input selection.

Run the [complete check](deadlines-replay.zip) from its extracted root or from this problem directory. The second command runs a short check of the examples and the opening reductions.

~~~sh
python3 -B deadlines/replay.py
python3 -B deadlines/replay.py --mode examples
~~~

## Construction from two half sorters

Complete the first matching and put each first minimum on the left and each first maximum on the right. Record the ones in the left half as one set of tokens and the zeroes in the right half as another. Number the right half in reverse. Internal comparators sort the indicators of each set. A comparator between the halves cancels two tokens if both are present. With no tokens on one side the other side must sort independently.

A depth-ten search on 18 wires can therefore start with two arbitrary nine-wire sorters in nine slots. The [one-token test](pulses.py) builds the graph of possible partners in the first layer. It returns a deficient subset when there is no perfect matching. The [exhaustive calculation](pulsecensus.cpp) recovers the known depth lower bounds at widths 6, 8, 10 and 12. At width 18 even [one common crossing schedule](networks/pulse18.txt) can pass every test where at least one side has at most one token and fail with two on each side.

The [crossing search](crossings.py) processes mixed inputs by total token count. It keeps nonminimal choices of gates. Its `--internal` mode allows additional comparisons inside a half that never exchange when that half runs alone. Such gates can matter after a cancellation. The program uses the more general weight argument in this mode and avoids applying the graph to a half whose internal gates could change.

The following commands replay the small censuses, test a pairing graph and synthesize a nine-layer sorter on 16 wires from two copies of the supplied eight-wire half. Each entry of the final argument list gives the partner of a left input in the reversed right half. A [checked result](networks/cancel16.txt) uses 61 comparisons.

~~~sh
python3 -B replay.py --stage pulses
python3 -B pulses.py 8 networks/half8.txt networks/half8.txt
python3 -B crossings.py networks/half8.txt networks/half8.txt 1 4 3 2 5 7 6 8
~~~

No enumeration of all nine-wire halves at depth nine has been completed. The two halves can differ, and an exhaustive proof would have to account for their pairings and all legal comparisons between them.

## Scope of the partial results

Write $V_i$ for the number of distinct binary words after the first $i$ layers. A word with many preimages counts once in this statistic.

- **Last layers.** On 18 wires at most 60 distinct words remain two layers from the end and at most 280 three layers from the end. The [ending count](capacity.cpp) examines 2,574 normalized two-layer forms and 124,452,294 triples. These are upper bounds on prefix images.
- **Opening layers.** The [two-layer filters](filters.py) are an antichain under inclusion of output sets up to coordinate permutation. The 651 types give [411 representatives](prefixes.txt) under reflection and complementation. The [minimal-image tests](minimal.py) distinguish the definition of saturation from the list of minimal images. Repeating an isolated first pair does nothing. Losing all such pairs from the list would drop 75 necessary orbits.
- **Another 17-wire construction.** Doğaç Eldenk's [73-comparison sorter](networks/eldenk17.txt) has depth ten. Its first four layers also cannot begin either projection of a depth-ten 18-wire sorter, by [six refutations](eldenk.py).
- **Endpoint restrictions.** A projection cannot start with the first four layers of [Dobbelaere's 17-wire network](networks/17.txt) or their reflection in a depth-ten solution. When a projection has $V_3=800$, it must have $V_4\ge360$. The [38 additional orbits](proofs/side359-map.txt) at smaller counts 356 through 358 are excluded on one actual projection and have [eleven-layer witnesses](networks/side359.txt). The full image then has at least 540 words. All 4,422 reduced fourth matchings through 539 on the two cubes and an ordered pair require total depth eleven. We count each matching once after erasing a repeated outside pair. At 531 and 532 the [first eight](proofs/cut531-map.txt) and [last six](proofs/end532-map.txt) orbits have [eight](networks/cut531.txt) and [six](networks/end532.txt) upper witnesses, respectively. There are 38 further orbits at [533](networks/end533.txt), [535](networks/end535.txt), [536](networks/end536.txt), [538](networks/end538.txt) and [539](networks/end539.txt). At 536, all 432 matchings use idle wires. The [twelve orbits at 530](networks/cube-small.txt) are excluded by [pinned projections](proofs/cut530-map.txt), two earlier inclusions and a [shared 18-wire test](proofs/shared530-map.txt). On 17 wires alone the smaller values [336](networks/cube17.txt), [350](networks/other17.txt), [352](networks/opening352.txt) and [354](networks/pair-projections.txt) are possible. The [proof maps](proofs/mates.txt) specify which side of each pair of projections supplies the obstruction.
- **Joint projection test.** Six [prefixes](jointmarks.py) need eleven layers even though both of their endpoint projections [extend separately in ten](networks/pair-projections.txt). These twelve witnesses keep every prefix gate at its original time after marking the first pair and deleting the endpoint. If one projected count is 800 after three layers, then at depth ten the fourth counts must sum to at least 760. The [sum test through 759](proofs/total759-map.txt) covers 5,706 lifts, including 504 in its [final 18 orbits](networks/total759.txt). The [fourteen additional orbits at 552](networks/shared552.txt) share [two tests on all 18 wires](proofs/shared552-map.txt). If the opposite endpoint lies in one of the two eight-wire cubes, its fourth count must reach 498 and the sum must reach 868. The [eight orbits at 541](proofs/off497-map.txt) and [two at 543](proofs/offsum-map.txt) cover the extra cases. These are conditional restrictions on a particular family.
- **Rank intervals.** After layers five through eight, each of wires 6 through 13 must still be able to carry at least 6, 5, 3 and 2 different ranks, respectively. Thus none can be idle at two successive times in the final four layers. The [forcing estimates](ranklimits.py) use the number of inputs, and the [adjacent rank tests](rankbands.py) allow either output and all matchings. Six [nine-wire witnesses](networks/loose-nine.txt) complement 26 refutations.
- **Single ranks.** [Selection tests](band.py) show that even producing just one specified rank from 6 through 13 on 18 wires takes at least nine layers. Each of those wires must be used in layer nine or ten. Selecting any one rank from 4 through 8 [on eleven inputs](eleven.py) or 4 through 9 [on twelve](twelve.py) takes exactly eight layers. The [full single-output table](spanchecks.py) through width twelve gives seven layers for rank three on 11 or 12 inputs, and six layers on 10. With four layers left, every signal of a ten-layer sorter at width 18 is confined to an interval of at most [13 ranks](selection/paper.pdf), improving the bound of 14 in the first paper. By a separate [insertion test](latefree.py), every signal in a ten-layer sorter on 18 inputs must depend on at least three inputs after layer five and at least seven after layer six. The largest width where a ten-layer sorter can keep an input untouched through layer six is [twelve](networks/late12.txt).
- **Merging lists.** [The complete classification](merging.py) for three or more nonempty sorted lists in two to five layers uses [25 constructions](networks/merge-lists.txt) and 32 refutations. In five layers at most 16 keys are possible. The first five layers of an 18-wire solution therefore have at most two connected components, even after any two inputs are fixed to extremes and their paths erased. Two more [product tests](components.py) and a late-insertion argument give this stronger conclusion at width 16.
- **Connectivity.** Every ten-layer sorter on 18 wires must be connected by layer five. Here the graph has one vertex per wire and an edge for every comparison so far. The proof uses [nine product tests](components.py), restrictions on late inputs, [seven- and nine-wire prefix families](shortprefix.cpp) and [six refutations](componentcuts.py) for the remaining splits. This holds with arbitrary first matchings and idle wires. The [disconnected eleven-layer example](networks/merge18.txt) meets this lower bound.
- **Seventeen-wire projections.** Every ten-layer sorter on 17 wires is connected by layer five, and [four layers do not suffice](networks/cube17.txt) to guarantee this. A singleton contradicts late insertion. The [ten refutations](componentcuts.py) handle all other splits, including $3+14$ and $4+13$ via a [5,739-set cover](proofs/cover9-sparse.txt) obtained by restricting both initial matchings. On 18 wires connectedness persists after deleting any one extreme path or any one first-layer edge. Incomparable words after five layers have Hamming distance at most 16.
- **Two deletions.** In a ten-layer sorter on 16 wires, a disconnected six-layer prefix must sort two blocks of eight separately. This can be done. The [18 refutations and contact argument](sixth.py) also show that this split cannot arise by deleting an extreme input from a ten-layer sorter on 17 wires. Thus after any two successive extreme deletions at width 18, the remaining 16 wires must be connected by layer six. Deleting any two comparisons of layer one also leaves the six-layer graph connected.
- **Layer four.** With a perfect first matching, a ten-layer sorter on 18 wires must have a component of at least ten wires by layer four. A first matching can always be completed when searching for existence. With idle first wires, the [two-nine exclusion](halves.py) still applies. If all components have at most eight wires, the [smaller component tests](largeparts.py) leave only groupings of sizes 5 + 5 + 8 or 5 + 6 + 7. If all components have at most six wires at that cut, the [minimum depth](factors.py) is eleven. For the attaining witness, use the first three layers of [the three blocks](networks/cells18.txt) followed by the first line of [the eight-layer completions](networks/cell-tails.txt).
- **Late inputs.** After fixing six inputs to extremes, record the number fixed low if a free input is still copied after six layers. Two such numbers cannot differ by one or three. The [terminal matching check](shifts.py) verifies the incompatibility. In particular any signal depending on exactly seven inputs at this cut is a single rank among them. In the perfect-first-layer case every signal depends on at least eight, and at equality it takes one of two consecutive ranks.
- **Endpoint timing.** Each endpoint in a compatible projection must have at least two contacts after the marked first comparison. The [timing argument](latefree.py) restricts a single contact to layer five. The [ten refutations](onecontact.py) exclude that case as well.
- **Independent parts.** If the first four layers have a $6+12$ split then a ten-layer sorter forces $V_4\ge504$ by the [twelve-wire enumeration](morewide.py). In an $8+10$ split with a minimum 32-word ten-wire factor the other factor must have at least 19 words. [The product tests](xfactors.py) also rule out $V_4=544$ for the split. The [common-test enumeration](tenpins.py) gives a sharp 19-word bound for one common test containing the sorted chain, up to permutation and reflected complement, inside every four-layer ten-wire image, both directly and after fixing one coordinate.
- **Interaction.** Label the smaller and larger outputs of the nine first comparisons as two rows. If the rows remain separate through layer six, the minimum depth is eleven. The [11-layer example](networks/twins18.txt) attains the bound.
- **Four remaining patterns.** The first ten layers of [this construction](networks/four18.txt) leave 23 different binary words. Exactly four are unsorted. Each is corrected by a single adjacent swap, at boundaries 6, 8, 10 and 12 respectively. Their preimage counts are 21, 146, 286 and 66. For the specified first five layers, [an exact lower bound](levels.py) requires at least four exceptional zero counts in depth ten. Keeping layers 4–10 of this candidate also permits [no sorting replacement of the first three layers](trajectories.py), regardless of image size. The four-level bound applies only to the specified five-layer prefix.
- **Small images.** At width 18 the minimum $V_3$ is 1,100. If the first three layers form a connected comparison graph, it is 1,308. Among prefixes with $V_3\le1308$ there are [130 images](image-cases.txt) up to permutation and complementation, 77 minimal under inclusion. With the additional restriction $V_4\le500$, there are [188 images](fourth-cases.txt) and [188 seven-layer sorting completions](networks/fourth-tails.txt). All 188 classes require seven further layers. Consequently a ten-layer sorter with $V_3\le1308$ must have $V_4\ge501$. The 29 shared tests have from 357 to 481 words. The [coordinate maps](proofs/fourth-links.txt) are checked on every test word. Neither restriction on $V_i$ is imposed on the general search.
- **Near misses.** Keeping layers 4–10 of [one candidate](networks/rank18.txt), no choice of the first three layers sorts. With $V_3\le1308$ the minimum number of failing inputs is 98. The [attaining network](networks/mix18.txt) sorts only after layer eleven. The [weighted enumeration](multiplicities.cpp) checks the full distribution at layer three for every optimum. Separate trajectory proofs exclude repairs of this candidate and two others confined to two layers or to comparisons meeting two wires. For the candidate with 98 failures even three wires are insufficient.
- **Counting failures.** For a [second fixed seven-layer ending](networks/seventy18.txt) the minimum under $V_3\le1308$ is 70. The [51-error](networks/fiftyone18.txt) and [53-error](networks/fiftythree18.txt) networks have identical images from layer three on, with different multiplicities. For their respective first five layers the errors at depth ten are [minimal over all five-layer endings](weighted.py). The witnesses include a final repair layer.
- **Forty-five failures.** The first ten layers of [this network](networks/fortyfive18.txt) sort 262,099 of 262,144 inputs. The extra layer repairs all 45 failures. The [weighted proof](weighted.py) excludes every better five-layer ending after that opening. The [nine choices of interior](fortyfive.py) exclude any improvement by arbitrary deletions and retiming inside, combined with new endpoint contacts. Both optima are conditional.
- **Retiming the endpoints.** The first ten layers of the [49-error network](networks/fortynine18.txt) fail on 5, 16, 24 and 4 inputs at zero counts 6, 8, 10 and 12. For each of the nine choices of an initial pair at the ends, [exhaustive insertion tests](subdiagrams.py) prove 49 is optimal under arbitrary omissions and retiming of its 16-wire interior with new comparisons incident to the ends. Of 1,378 omission sets in range, eight allow better separate costs, but both endpoints then require wire 6 at layer four. On 19 particular 17-wire schedules the same method enumerates all 136 sorting subdiagrams and excludes insertion at either end in depth ten. [Deleting a further extreme](cores.py) gives 333 different 16-wire schedules. None of the 4,306 sorting omission sets admits both endpoint insertions separately, even with different retimings. [Weight49](proofs/Weight49.lrat.xz) also proves the 49-input minimum for the fixed first five layers over every five-layer ending.
- **Prescribed diagrams.** A solution cannot retain any of [four particular 17-wire diagrams](skeleton.py) after deleting at most two comparisons, even allowing arbitrary additional gates and retiming. Retained gates must respect their original order on each wire, and the placement of the old wires must be order-preserving. A solution with a different interior is not excluded by those tests.

Every [two-layer representative](prefixes.txt) still has unclassified continuations. A partial search with a finite conflict budget proves nothing about unsatisfiability. The [fourth-layer ledger](fourth-frontier.txt) records 264 named embeddings. They directly exclude all 188 classes. The ledger also gives all 47 proper inclusions between classes. The conditions on the numbers of words leave other continuations open.

## Replay from a clean checkout

Use Python 3.10 or later with the standard library including `lzma`, and a C++17 compiler named `c++`. From the repository root run

~~~sh
cd problems/42-ten-layers
python3 -B replay.py
~~~

This is an offline replay. It checks the constructions, regenerates the enumerations and the SAT formulas, and verifies the compressed [positive-hint LRAT proofs](proofs/) through the empty clause. It needs no SAT solver, downloaded paper, or saved search directory. C++ helpers build locally under `.build/`. A full replay includes large enumerations and is much longer than the binary check above.

For an interruptible local run, use `python3 -B replay.py --resume` from the start and repeat it after interruption. The cache in `.build/verified` is keyed by the programs, enumerations and proof index. Each compressed proof is hashed even when its check is reused. A fresh run without `--resume` ignores these local records. The [proof index](proofs/index.tsv) includes SHA-256 digests, test and clause counts, and proof statistics. `--lrat CASE` expands one proof to standard output, joining numbered pieces where needed.

To run individual stages in the order used by the full replay, use the following loop in a POSIX shell.

~~~sh
stages=$(python3 -B replay.py --stages) || exit 1
for part in $stages
do
    python3 -B replay.py --stage "$part" || exit 1
done
~~~

For smaller runs, these commands list proof names, check selected proofs, regenerate one DIMACS formula and rerun part of the three-layer census.

~~~sh
mkdir -p .build
python3 -B replay.py --list
python3 -B replay.py Listed77 Listed78
python3 -B replay.py Divided8-4 Contact4-5 Contact5-6 Contact5-7 Contact5-8
python3 -B replay.py ThreeFourteen FourThirteen
python3 -B replay.py Weight45 Weight49 Weight51 Weight53
python3 -B replay.py Third11 Loose3-1 Loose4-4
python3 -B pinpair.py
python3 -B replay.py Direct17 MateA17 Opp417 Opp517
python3 -B replay.py Pair521 Pair541 Pair546 Pair549A Pair549B Side371
python3 -B replay.py Side373A Side373B Side373C Side373D Side373E Full486
python3 -B replay.py Full392 Full399 Side374A Side374B Side404A Side404B
python3 -B replay.py Group382 Group433 Group357 Group446
python3 -B replay.py Lists5-22 Divide11 EightD NineC SevenA Split12 Split13
python3 -B componentcuts.py
python3 -B replay.py FourA FourB FourC FourD FivePivot SixSlice
python3 -B replay.py EightNineA EightNineB EightNineC SevenTenA SevenTenB SixEleven TwoFifteen FiveTwelve
python3 -B replay.py Levels5 Levels6 FrontFour
python3 -B replay.py SevenPair00 SevenPair01 SevenPair11 EightPair00 EightPair01 EightPair11
python3 -B replay.py Together378 Together468
python3 -B replay.py Band9-1 Band9-20
python3 -B replay.py Restrict9-1 Rank11-6-20 Rank12-6-34
python3 -B replay.py --dimacs Direct17 > .build/Direct17.cnf
python3 -B third.py 18 --range 1 25
~~~

An individual LRAT check verifies the refutation of the named formula. The other stages check which networks the formulas cover. The range command checks only the specified interval. With `--skip-third`, the driver trusts the supplied two third-layer catalogues instead of rebuilding them. Do not use this option for a complete verification.

The search used [CaDiCaL](https://github.com/arminbiere/cadical/tree/4198d817d0dcde5b1240eefbff70b555b7df2af9) and [DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985). To repeat a separate deletion-aware replay with the latter project's `lrat-check` on the path, use

~~~sh
mkdir -p .build
python3 -B replay.py --dimacs Direct17 > .build/Direct17.cnf
python3 -B replay.py --lrat Direct17 > .build/Direct17.lrat
lrat-check .build/Direct17.cnf .build/Direct17.lrat
~~~

## Resume the search

Only the optional [search driver](search.py) needs `cadical` and `drat-trim` on the path. Use a different checkpoint directory for each instance. An existing state file fixes the prefix, depth, width, wire ordering and already required test inputs. A new run keeps those tests and restarts the solver. To run longer, raise `--conflicts`. A final model is checked on every binary input. For a completed exclusion the driver regenerates the formula and checks the stored LRAT.

~~~sh
python3 -B search.py --index 290 --screened --work .build/prefix-290 --conflicts 100000
python3 -B search.py --index 290 --work .build/prefix-290 --conflicts 250000
python3 -B search.py --image 4 --work .build/third-4
python3 -B search.py --fourth 187 --work .build/fourth-187
~~~

- `--index` is **one-based** and selects a line from `prefixes.txt`. The optional `--screened` flag initializes a new depth-ten search from the [stored test subsets](screened.json.xz).
- `--image` and `--fourth` are **zero-based**. They select labels in `image-cases.txt` and `fourth-cases.txt`, respectively. Use the latter with `fourth-frontier.txt`.
- `--prefix FILE --layers K` takes the first $K$ lines of any valid matching list. `--replay` checks a completed local witness or proof in the selected work directory.
