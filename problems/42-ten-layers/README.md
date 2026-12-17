# 42 · Ten Layers

**Open.** The checked bounds are $10\le D(18)\le11$. The size of a network is its total number of comparisons. The depth is its number of parallel layers. The [18-input table](https://bertdobbelaere.github.io/sorting_networks.html#N18L78D11) lists 77 comparisons at depth 12 and 78 at depth 11. A depth-ten solution could use up to 90 comparisons under the matching rule. The search imposes no additional size limit.

## Reproduce the bounds

From this directory run the following commands with Python 3.10 or later.

~~~sh
python3 -B check.py 18 11 networks/18.txt
python3 -B check.py 17 10 networks/17.txt
python3 -B projections.py
~~~

[The 18-wire construction](networks/18.txt) uses one line per layer and one-based wire numbers. A token `i,j` with $i<j$ sends the smaller value to $i$. Wires absent from a line are idle. [The standalone checker](check.py) rejects illegal and overlapping pairs, then compares each output with the sorted input on the original wires. It checks all 262,144 binary inputs for the eleven-layer witness.

For any threshold $c$, the map $x\mapsto [x>c]$ commutes with min and max, and thus with the network. If an output pair is inverted, taking the smaller value as the threshold produces a binary inversion at the same positions. This proves that the binary test suffices for all keys in a total order.

[Ehlers and Müller, Theorems 1 and 2](https://arxiv.org/abs/1501.06946) proved $D(17)=10$. Fix a maximum on wire 18. It stays there, and a comparison with it leaves the other wire unchanged. Erasing that wire and its incident gates leaves a 17-wire sorter in at most the original depth. This gives the lower bound of ten. We use the published lower-bound computation without repeating its 609 exclusions. [Leaps in Bounds](https://leapsinbounds.org/constants/sorting-network-depth-18/) lists 10 as the literature lower bound, 5 as its separately verified Lean lower bound and 11 as its checked upper bound.

Al-Haj Baddar and Batcher [established the eleven-layer upper bound](https://doi.org/10.1142/S0129626409000092). Bert Dobbelaere supplies the particular reference networks used here. Daniel Munro recorded the [public construction certificate](https://github.com/daniel-munro/leaps-in-bounds/blob/5322d04ee2f8e7b8151d62d16b6473c26f955f8d/certificates/sorting-network-depth/sorting-network-depth-18-upper-11.yml). The numbered files from 2 through 18 and the size-oriented 16-wire example come from [SorterHunter](https://github.com/bertdobbelaere/SorterHunter/tree/96e784d9736f0b83e18eec700bb753a74ec03fc6/Networks/Sorters) under [its MIT license](networks/LICENSE). With local clones containing the two linked revisions, the optional command below compares the gate lists with the JSON objects, the relevant entries in both HTML tables and the 17- and 18-wire Leaps certificates.

~~~sh
python3 -B sources.py /path/to/SorterHunter /path/to/leaps-in-bounds
~~~

## What two projections tell us

Pinning a minimum on wire 1 and pinning a maximum on wire 18 give two separate 17-wire sorters. Complete the first matching on unused inputs and relabel one pair to $(1,18)$, tracking exchanges of wire labels on exit from each reversed comparator. Sorted inputs force the final permutation to be the identity. Later repeats of that pair are redundant.

After deleting the two endpoints separately, both projected sorters have the same 16-wire interior at every time. The first interior layer is perfect and the surviving outside wire is idle in each first layer. Later simultaneous outside contacts must have distinct partners. Conversely, take two such sorters, unite their layers and add the marked first pair. After that comparison either the first bit is zero or the last bit is one. The appropriate projected sorter sorts the remaining inputs. Thus a compatible pair is necessary and sufficient.

[The projection checks](projections.py) include controls at solved widths, exhaustive tests on four wires and both insertions into the fixed 17-wire reference. No assumption of an exhaustive catalogue of optimal 17-wire networks enters these tests.

### When only one layer remains

Fix a nine-layer prefix with a full first matching. For **every** first pair, pin a minimum at one input and then, in a separate test, a maximum. After each deletion ask if one layer can finish the projected 17-wire prefix. [All 18 tests together are necessary and sufficient](pinlast.py), even with independently chosen last matchings.

With a pair passing both tests placed at the endpoints, any 16 passing tests allow a last layer with at most two failing binary inputs. With 17 passes the bound is one. These counts are for those marked labels. At width 18 the bounds are sharp for prefixes of unrestricted depth. The examples have 25 and 26 layers, so they give no depth-ten upper bound.

## Scope of the partial results

Write $V_i$ for the number of distinct binary words after the first $i$ layers. A word with many preimages counts once in this statistic.

- **Opening layers.** The [two-layer filters](filters.py) are an antichain under inclusion of output sets up to coordinate permutation. The 651 types give [411 representatives](prefixes.txt) under reflection and complementation. The [minimal-image tests](minimal.py) distinguish the definition of saturation from the list of minimal images. Repeating an isolated first pair does nothing. Losing all such pairs from the list would drop 75 necessary orbits.
- **Endpoint restrictions.** A projection cannot start with the first four layers of [Dobbelaere's 17-wire network](networks/17.txt) or their reflection in a depth-ten solution. When a projection has $V_3=800$, it must have $V_4\ge356$. The full image then has at least 533 words. All 2,442 fourth matchings through 532, counting each once after erasing a repeated outside pair, require total depth eleven. At 531 and 532 the [first eight](proofs/cut531-map.txt) and [last six](proofs/end532-map.txt) orbits have [eight](networks/cut531.txt) and [six](networks/end532.txt) upper witnesses, respectively. The [twelve orbits at 530](networks/cube-small.txt) are excluded by [pinned projections](proofs/cut530-map.txt), two earlier inclusions and a [shared 18-wire test](proofs/shared530-map.txt). On 17 wires alone the smaller values [336](networks/cube17.txt), [350](networks/other17.txt), [352](networks/opening352.txt) and [354](networks/pair-projections.txt) are possible. The [proof maps](proofs/mates.txt) specify which side of each pair of projections supplies the obstruction.
- **Joint projection test.** Six [prefixes](jointmarks.py) need eleven layers even though both of their endpoint projections [extend separately in ten](networks/pair-projections.txt). These twelve witnesses keep every prefix gate at its original time after marking the first pair and deleting the endpoint. If one projected count is 800 after three layers, then at depth ten the fourth counts must sum to at least 750. The [fourteen additional orbits at 552](networks/shared552.txt) share [two tests on all 18 wires](proofs/shared552-map.txt). If the opposite endpoint lies in one of the two eight-wire cubes, its fourth count must reach 488 and the sum must reach 844. These are conditional restrictions on a particular family.
- **Single ranks.** [Selection tests](band.py) show that even producing just one specified rank from 6 through 13 on 18 wires takes at least nine layers. Each of those wires must be used in layer nine or ten. Selecting any one rank from 4 through 8 [on eleven inputs](eleven.py) or 4 through 9 [on twelve](twelve.py) takes exactly eight layers. Using this in an [insertion test](latefree.py), every signal in a ten-layer sorter on 18 inputs must depend on at least three inputs after layer five and at least seven after layer six. The largest width where a ten-layer sorter can keep an input untouched through layer six is [twelve](networks/late12.txt).
- **Merging lists.** [The complete classification](merging.py) for three or more nonempty sorted lists in two to five layers uses [25 constructions](networks/merge-lists.txt) and 32 refutations. In five layers at most 16 keys are possible. The first five layers of an 18-wire solution therefore have at most two connected components, even after any two inputs are fixed to extremes and their paths erased. Two more [product tests](components.py) and a late-insertion argument give this stronger conclusion at width 16.
- **Connectivity.** Every ten-layer sorter on 18 wires must be connected by layer five. Here the graph has one vertex per wire and an edge for every comparison so far. The proof uses [nine product tests](components.py), restrictions on late inputs, [seven- and nine-wire prefix families](shortprefix.cpp) and [six refutations](componentcuts.py) for the remaining splits. This holds with arbitrary first matchings and idle wires. The [disconnected eleven-layer example](networks/merge18.txt) meets this lower bound.
- **Seventeen-wire partitions.** Through five layers a ten-layer sorter on 17 wires admits none of the partitions $2+15$, $5+12$, $6+11$, $7+10$ and $8+9$. This applies separately to each projection. The [eight refutations](componentcuts.py) use [small image families](shortprefix.cpp) and necessary paths for a late insertion. With a perfect first matching on 18 wires, every partition into two odd parts has at least two crossings by layer five. Erasing a single first edge leaves the five-layer graph connected.
- **Late inputs.** After fixing six inputs to extremes, record the number fixed low if a free input is still copied after six layers. Two such numbers cannot differ by one or three. The [terminal matching check](shifts.py) verifies the incompatibility. In particular any signal depending on exactly seven inputs at this cut is a single rank among them. In the perfect-first-layer case every signal depends on at least eight, and at equality it takes one of two consecutive ranks.
- **Endpoint timing.** An endpoint with just one contact after the marked pair must make it in layer five. Only openings 290, 292, 298, 318 and 324 permit the necessary second matching for such a contact.
- **Interaction.** Label the smaller and larger outputs of the nine first comparisons as two rows. If the rows remain separate through layer six, the minimum depth is eleven. The [11-layer example](networks/twins18.txt) attains the bound.
- **Four remaining patterns.** The first ten layers of [this construction](networks/four18.txt) leave 23 different binary words. Exactly four are unsorted. Each is corrected by a single adjacent swap, at boundaries 6, 8, 10 and 12 respectively. Their preimage counts are 21, 146, 286 and 66. For the specified first five layers, [an exact lower bound](levels.py) requires at least four exceptional zero counts in depth ten. Keeping layers 4–10 of this candidate also permits [no sorting replacement of the first three layers](trajectories.py), regardless of image size. The four-level bound applies only to the specified five-layer prefix.
- **Small images.** At width 18 the minimum $V_3$ is 1,100. If the first three layers form a connected comparison graph, it is 1,308. Among prefixes with $V_3\le1308$ there are [130 images](image-cases.txt) up to permutation and complementation, 77 minimal under inclusion. With the additional restriction $V_4\le500$, there are [188 images](fourth-cases.txt) and [188 seven-layer sorting completions](networks/fourth-tails.txt). At least 163 of those classes require all seven additional layers, including every case with $V_4\le487$. Of the 25 unresolved classes, 23 are minimal under inclusion. Shared tests range from 357 to 446 words. The [coordinate maps](proofs/fourth-links.txt) are checked on every test word. Neither restriction on $V_i$ is imposed on the general search.
- **Near misses.** Keeping layers 4–10 of [one candidate](networks/rank18.txt), no choice of the first three layers sorts. With $V_3\le1308$ the minimum number of failing inputs is 98. The [attaining network](networks/mix18.txt) sorts only after layer eleven. The [weighted enumeration](multiplicities.cpp) checks the full distribution at layer three for every optimum. Separate trajectory proofs exclude repairs of this candidate and two others confined to two layers or to comparisons meeting two wires. For the candidate with 98 failures even three wires are insufficient.
- **Prescribed diagrams.** A solution cannot retain any of [four particular 17-wire diagrams](skeleton.py) after deleting at most two comparisons, even allowing arbitrary additional gates and retiming. Retained gates must respect their original order on each wire, and the placement of the old wires must be order-preserving. A solution with a different interior is not excluded by those tests.

Every [two-layer representative](prefixes.txt) still has unclassified continuations. A partial search with a finite conflict budget proves nothing about unsatisfiability. The [fourth-layer ledger](fourth-frontier.txt) uses `excluded` only when a refutation is available directly or by inclusion. A `covered` case remains undecided but has a smaller representative to search first. A completion of the larger image would also complete that smaller one after untangling. An `open` case has no smaller representative in this list and no recorded exclusion.

## Replay from a clean checkout

Use Python 3.10 or later with the standard library including `lzma`, and a C++17 compiler named `c++`. From the repository root run

~~~sh
cd problems/42-ten-layers
python3 -B replay.py
~~~

This is an offline replay. It checks the constructions, regenerates the enumerations and the SAT formulas, and verifies the compressed [positive-hint LRAT proofs](proofs/) through the empty clause. It needs no SAT solver, downloaded paper, or saved search directory. C++ helpers build locally under `.build/`. A full replay includes large enumerations and is much longer than the binary check above.

The stages can also be run independently. Keep a record of the stages that passed if a machine may be interrupted.

~~~sh
for part in basics networks openings census families images marks placements multiplicities proofs
do
    python3 -B replay.py --stage "$part" || exit 1
done
~~~

For smaller runs, these commands list proof names, check selected proofs, regenerate one DIMACS formula and rerun part of the three-layer census.

~~~sh
mkdir -p .build
python3 -B replay.py --list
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
python3 -B -c 'import lzma, shutil, sys
with lzma.open("proofs/Direct17.lrat.xz") as source:
    shutil.copyfileobj(source, sys.stdout.buffer)' > .build/Direct17.lrat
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
