# How much information reaches each wire?

After four layers an output can have at most sixteen input ancestors. Suppose **every wire reaches that limit**. On eighteen wires the connections between the comparisons then have just two possible shapes, up to relabeling the comparisons within a layer. Each admits an eleven-layer sorter. Whether ten layers can sort eighteen inputs remains open, both under this restriction and without it.

![One pair reaches eight comparisons in layer four by two different routes](cover.svg)

The colored lines trace every path from gate 0 in the first layer. Other sloping lines are omitted. Each gate sends one result straight and the other forward by the indicated step, counting modulo nine. On the left, gate 0 can reach gates 0, 1, 2 and 3 in the third layer. On the right it can reach gates 0, 1, 4 and 5. In both cases it reaches eight gates in layer four, each with two outputs.

## Why the smaller example matters

On ten wires, seven layers suffice for sorting. But if **all ten wires** have eight ancestors after three layers, sorting takes at least eight layers. The examples and the proof trees below establish both bounds. A comparison gives its two outputs the same ancestors, while an idle wire has at most four ancestors at that cut. Thus eight is the largest possible number of full cones in layer three of a seven-layer sorter. The [31-comparison example](eight10.txt) attains eight.

This also shows why it would be unsafe to assume the largest possible cones when looking for a sorter of least depth. A cone is the set of inputs connected to a position by a path of comparisons and wire segments. It describes possible dependence. In the full cones here, every one of those inputs really can affect the signal.

| Inputs | Full cones at the cut | Depth | Comparisons | Layers |
|---:|---:|---:|---:|---|
| 6 | 6 after layer 2 | 5 | 12 | [Step 1](cycle6.txt) |
| 10 | 8 after layer 3 | 7 | 31 | [Two smaller cones](eight10.txt) |
| 10 | 10 after layer 3 | 8 | 34 | [Steps 1, 2](cycle10.txt) |
| 18 | 18 after layer 4 | 11 | 85 | [Steps 1, 2, 4](order124.txt) |
| 18 | 18 after layer 4 | 11 | 88 | [Steps 1, 4, 2](order142.txt) |

The last two examples illustrate the two shapes. [Bert Dobbelaere's 78-comparison network](../networks/18.txt) gives the same depth with fewer comparisons. The number of comparisons and the number of layers are separate objectives.

## Replay

Run from the parent directory in a checkout or at the root of the extracted replay archive. Python 3.10 or newer with the standard library suffices. The replay uses no solver or internet connection.

~~~sh
python3 -B cones/replay.py
~~~

To check just the gate lists on all 262,144 binary inputs, run

~~~sh
python3 -B check.py 18 11 cones/order124.txt
python3 -B check.py 18 11 cones/order142.txt
~~~

The lists use one line per matching. In `i,j` the lower number receives the smaller value. Wire numbers start at 1. The scalar checker compares the final list with the sorted input on the original wires. Applying a threshold before a min or max gives the same result as applying it afterward. An inverted pair of outputs remains inverted for a threshold between the two values. This explains why binary checking suffices.

For resumable local checks, append `--state check.progress` to the replay command. Repeating it verifies the file fingerprints, trusts earlier completed checks and repeats the most recent check. Use the command without this option for an independent replay.

## What the certificates cover

With ten full cones after three layers, fix the first pairing on ten wires. The gate graph then has one shape. At each of the ten gates in the first two layers, choose which outgoing edge receives the smaller value. Each such decision is one bit of the **port code**. The 1,024 assignments give 68 representatives after rotations, reflection and duality. The direct census in [audit.py](audit.py) takes another route. It checks the 945 possible full second matchings and all third matchings that can give full cones. The resulting 12,288 physical prefixes map to the same 68 cases.

[ten.xz](ten.xz) contains one exclusion tree per representative. [trees.py](trees.py) computes the possible words after three layers. At each node, the indicated word fails on the required gates. A successful completion must make a first additional exchange somewhere along that word's path. The children cover every such choice. A leaf has none. The trees have 129,893 nodes and 41,609 leaves. They allow arbitrary pairs and idle wires in every remaining layer. There is no size limit beyond disjointness. The checker does not import the generator. To make a fresh archive and verify its contents independently, run the following commands in the same directory as above. The first command requires a new output path.

~~~sh
python3 -B cones/generate.py fresh.xz
python3 -B -c "import lzma, sys; sys.path.insert(0, 'cones'); import trees; print(len(trees.read_trees(lzma.open('fresh.xz').read())[1]))"
~~~

The archive uses XZ compression. Each record starts with a two-byte port code and a four-byte node count, both unsigned little-endian. One byte per node follows in preorder. A byte indexes the increasing list of distinct cut words, starting at zero. Bit zero is wire 1. Candidate exchanges are ordered by layer, then by smaller and larger wire. A child selects one and forbids the earlier candidates.

[openings.py](openings.py) checks the graphs, recomputes image sizes and runs an independent packed binary simulation. For each 18-wire example it marks each of the nine first pairs in turn, places it at the ends by relabeling and follows the two deletions separately. Each resulting pair of 17-wire sorters has the same interior and distinct simultaneous outside partners. [moments.py](moments.py) reconstructs the diagrams from the signs of correlations with pairs of input bits.

The proof trees concern ten wires only. No finite search budget or unsuccessful construction run enters the lower bound. The programs check finite claims and constructions. The general classification and the proof that the cases suffice are mathematical arguments.

## Credit

The 17- and 18-wire reference networks are from [Dobbelaere's tables](https://bertdobbelaere.github.io/sorting_networks.html) under the [included license](../networks/LICENSE). [Al-Haj Baddar and Batcher](https://doi.org/10.1142/S0129626409000092) established the eleven-layer bound. [Ehlers and Müller](https://arxiv.org/abs/1501.06946) proved the ten-layer minimum at width seventeen. Fixing a maximum on wire 18 and erasing it gives the lower bound of ten for eighteen wires. The replay checks the reference constructions and uses the published seventeen-wire lower bound without repeating that computation. [Leaps in Bounds](https://leapsinbounds.org/constants/sorting-network-depth-18/) lists the literature bounds separately from its formal checks.
