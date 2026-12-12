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

Al-Haj Baddar and Batcher [established the eleven-layer upper bound](https://doi.org/10.1142/S0129626409000092). Bert Dobbelaere supplies the particular reference networks used here. Daniel Munro recorded the [public construction certificate](https://github.com/daniel-munro/leaps-in-bounds/blob/c933f2a8d8eeacc8bd5b7a03ffaa865ef402f826/certificates/sorting-network-depth/sorting-network-depth-18-upper-11.yml). The numbered files from 2 through 18 and the size-oriented 16-wire example come from [SorterHunter](https://github.com/bertdobbelaere/SorterHunter/tree/94a27c5c4a75c7719c2acb247e42fc91c3af6c56/Networks/Sorters) under [its MIT license](networks/LICENSE). With local clones containing the two linked revisions, the optional command below compares the gate lists with the JSON objects, the relevant entries in both HTML tables and the 17- and 18-wire Leaps certificates.

~~~sh
python3 -B sources.py /path/to/SorterHunter /path/to/leaps-in-bounds
~~~

## What two projections tell us

Pinning a minimum on wire 1 and pinning a maximum on wire 18 give two separate 17-wire sorters. Complete the first matching on unused inputs and relabel one pair to $(1,18)$, tracking exchanges of wire labels on exit from each reversed comparator. Sorted inputs force the final permutation to be the identity. Later repeats of that pair are redundant.

After deleting the two endpoints separately, both projected sorters have the same 16-wire interior at every time. The first interior layer is perfect and the surviving outside wire is idle in each first layer. Later simultaneous outside contacts must have distinct partners. Conversely, take two such sorters, unite their layers and add the marked first pair. After that comparison either the first bit is zero or the last bit is one. The appropriate projected sorter sorts the remaining inputs. Thus a compatible pair is necessary and sufficient.

[The projection checks](projections.py) include controls at solved widths, exhaustive tests on four wires and both insertions into the fixed 17-wire reference. No assumption of an exhaustive catalogue of optimal 17-wire networks enters these tests.
