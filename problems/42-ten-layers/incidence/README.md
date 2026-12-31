# Three layers left

Can a given opening be completed by three matchings? On 18 wires this test uses **115 Boolean variables**. They describe the first and last of the three layers. The program constructs the middle layer from the answers. Both the opening and the final answer use the original wire order.

The general question is still open. The verified range is $10\le D(18)\le11$. Three layers after a **given** seven-layer opening are a smaller question. A decision about depth ten still requires a construction or a proof covering all possible openings.

## Why ranks have to travel together

![Two four-wire endings on ranks 1, 3, 2, 4. Sending both low ranks through the same link leaves 3 above 2. Sending one low rank through each link sorts the input.](incidence.svg)

Treat the first remaining layer as empty. In both diagrams, either of the middle comparisons sends one key to each final pair. Every key considered alone has a path to its destination.

On the left, ranks 1 and 2 enter the same comparison. Only one of them can reach the top pair. On the right, different comparisons deliver the two ranks. This is the only extra kind of conflict needed after checking the reachable ranks in a three-layer ending with an adjacent last matching and links between consecutive final blocks.

The test reads the smallest and largest ranks possible on a wire after a proposed comparison. It also records which two wires can change together when the number of zeros rises by two. A pair of nested binary words witnesses each such change.

## How much does linking the words save?

A **level** is a fixed number of zeros. At the cut, choose some wire positions. Check whether the bits seen there can occur on an input of the same level that the proposed ending sorts. The linked test asks the same question about two nested sets of zeros whose sizes differ by one or two. The two successful extensions must also be nested.

The table gives the smallest universal number of positions to observe on 18 wires when the last matching is adjacent. Each test uses **every choice** of the indicated number of positions. An observation may have a different successful extension each time.

| Layers left | One level at a time | Linked levels |
|---:|---:|---:|
| 3 | 4 | 2 |
| 4 | 8 | 4 |
| 5 | 9 | 8 |
| 6 or more | 9 | 9 |

The small examples in [witnesses.py](witnesses.py) prove why fewer positions can miss a failure. For example, at depth five the construction has eight disjoint swaps. Every choice of seven observed wires misses both ends of one swap. That swap makes the relevant words pass while preserving all seven observations.

## Replay or try an opening

Use Python 3.10 or newer with assertions enabled. The [offline archive](../incidence-replay.zip) contains the source, data, network license and independent scalar checker. Run from the root of the unpacked archive or from the project directory containing `check.py`.

~~~sh
python3 -B incidence/replay.py
python3 -B incidence/finish.py 18 networks/18.txt --layers 8
python3 -B check.py 18 11 incidence/assembled18.txt
~~~

The 56 words after layer eight of [the reference network](../networks/18.txt) suffice to find a different ending with 21 comparisons. The resulting [82-comparison network](assembled18.txt) takes eleven layers. The reference uses 78 comparisons in the same depth. Both are checked on all 262,144 binary inputs.

For a negative example, save and then check a proof. Choose a fresh filename for `--save`.

~~~sh
python3 -B incidence/finish.py 7 networks/7.txt --layers 2 --save seven-proof.json
python3 -B incidence/finish.py 7 networks/7.txt --layers 2 --check seven-proof.json
~~~

The input format is one layer per line, with space-separated pairs such as `1,3 2,4`. Indices start at one. An empty line is an idle layer. Use `--layers` to take an initial segment. Without it, every supplied row belongs to the opening.

For a resumable run, repeat `python3 -B incidence/replay.py --state progress.txt`. A checkpoint is trusted local state. Restart checks the file signatures and order, repeats the last completed job and continues. Omit `--state` to recompute every result.

## What is verified

- [three_layers.py](three_layers.py) constructs the intervals, observed pairs and local clauses. Every rejected boundary fixes at most four partner choices. [proof.py](proof.py) checks both branches of the saved split tree with a separate unit propagation procedure.
- [seven.json](seven.json) has one refutation per representative in the order of [small.py](small.py). A cut record starts with a zero count and gives the zero-based partners on the nearby sites in increasing site order. A tree stores a positive variable number followed by its two subtrees, true branch first. A zero ends a branch by contradiction.
- [independent.py](independent.py) checks the rank criterion on 661,265 permutations and layer choices through width five. It also checks every reachable binary image through width four against direct enumeration of the remaining matchings.
- [prices.py](prices.py) audits the short counting proof of the classical nine-wire lower bound. The proof itself needs no computation. A separate [enumeration](small.py) recovers the lower bounds at widths seven and nine.
- The starting networks are from [Bert Dobbelaere's tables](https://bertdobbelaere.github.io/sorting_networks.html) and the accompanying [license](../networks/LICENSE). Ian Parberry established the [nine-wire lower bound](https://doi.org/10.1007/BF02090393). Thorsten Ehlers and Mike Müller proved [the seventeen-wire bound](https://arxiv.org/abs/1501.06946). Al-Haj Baddar and Batcher gave the [eleven-layer construction](https://doi.org/10.1142/S0129626409000092). The [depth record](https://leapsinbounds.org/constants/sorting-network-depth-18/) distinguishes the literature result from its formal certificates.
