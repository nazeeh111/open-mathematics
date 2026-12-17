# Checking the finite assertions

Run the commands from the article directory containing both `checks/` and `lean/`. In the source archive that directory is `anc/separators/`. The programs require a C++17 compiler called `c++` with 128-bit integer support, a 64-bit host and Python 3.11 or later with its standard library. Use normal Python assertion checking. The checks run locally.

## Short run

```sh
python3 -B checks/verify.py --small --replay-only
```

This checks the small signed sides, all the four- and six-port certificates, the displayed routing tables, the 85-vertex colouring, the small graph identities and the auxiliary rank calculations. It also checks the first six orders of the triangle property using the supplied positive witnesses in [samples](samples/). It does not cover the remaining orders of that property.

## Complete run

```sh
python3 -B checks/verify.py --full --jobs 2 --cache .build/full
```

The larger triangle records are regenerated deterministically. The complete run is a substantial computation. Allow several GB of free space. The `--jobs` option bounds the pool size. To resume after interruption, use exactly the same cache and command. Do not launch concurrent copies on the same cache.

The cache is a local working directory. Use a fresh directory for a fresh run. In particular do not rely on untrusted cached binaries or completion receipts. The driver preserves evidence for inspection. Complete word files are checked against the distributed digests. An interrupted word file is trimmed to complete lines, and its root keys are checked against the census before the missing suffix is filled in. The separate reader subsequently checks the whole block. A replay receipt is reused only at the recorded input, word stream and verifier executable hashes. The catalogue check similarly pins the inputs and executable.

To exercise all finders, including the smaller auxiliary searches, start with an empty cache and use

```sh
python3 -B checks/verify.py --full --regenerate --cache .build/regenerate
```

After the word files exist, the following command checks the distributed manifest and replay receipts without starting a finder for the triangle proof.

```sh
python3 -B checks/verify.py --full --replay-only --cache .build/full
```

For a separate reader-only run, use a new cache and copy just the complete `.words` files into its triangle subdirectory. Its name is computed by `getroot` in [pool.py](pool.py). The command below creates that directory and prints its path. The verifier reconstructs the block inputs, recompiles the second checker and requires the distributed word hashes.

```sh
python3 -B -c 'import sys; sys.path.insert(0,"checks"); from pool import getroot; print(getroot(".build/reader"))'
python3 -B checks/verify.py --full --replay-only --cache .build/reader
```

Copy the word files between these two commands. Samples through order eleven are supplied automatically.

## What the certificates prove

[coverage.txt](coverage.txt) records blocks of at most 4,096 quartic graph6 inputs. The block name gives the order and the zero-based offset. The columns give the input count, the qualifying graphs with triangles, the number of rooted triangles, the number of odd switching classes checked, the number of ternary words, and SHA-256 hashes of the exact input and certificate byte streams. The reader treats the graph catalogue and the certificates as separate inputs.

* [cover.py](cover.py) and the earlier [catalogue.cpp](../../checks/catalogue.cpp) check simplicity, degree, distinct canonical forms and orbit masses. They compare the total number of labelled graphs with a separate recurrence on degree counts, before filtering. The catalogue is [quartic.g6.gz](../../checks/data/quartic.g6.gz).
* [tri.cpp](tri.cpp) searches for sufficient routings. A record gives a graph6 word, the triangle as a vertex bitmask, a success bit, the number of listed witnesses and the ternary words. Each digit is one of the three ways to pair four incident edges. Every local routing determines such digits at its nonterminals. A witness can serve many signings.
* [replay.cpp](replay.cpp) parses the input graph afresh, tests the connectivity conditions and enumerates the required triangles. It builds its own spanning tree and uses a different coordinate system for signs. It takes equivalence classes of edges under the listed pairings and checks degrees, simplicity, terminal incidences and disjointness where the passages are joined. It checks the parity conditions for every odd switching class, including the intersection that makes a triangle available. Two distinct available triangles are required. The proof needs no assertion that the finder explored every word.
* [validation.py](validation.py) tests rejection of omitted and duplicated representatives and of missing, extra, reordered, out-of-range and insufficient witnesses. [check.py](check.py) handles the replay pool. [verify.py](verify.py) compares every field of the recomputed table with the distributed one.

## Other checks

* [small-replay.cpp](small-replay.cpp) enumerates transition systems on signed sides with three through seven nonterminals and the selected nine-vertex interiors. [small-search.py](small-search.py) enumerates simple paths and residual cycles by growing them edge by edge. The two methods give [the same counts](small.txt). The order of the graph6 inputs is the **closure** order, three larger than the interior.
* [regions.cpp](regions.cpp) checks the subcubic graphs in [regions.txt](regions.txt), including their labelled counts. [forest-replay.cpp](forest-replay.cpp) constructs the contact diagrams, checks each supplied forest in [forests.txt.gz](forests.txt.gz), tests all the required parity vectors and reproduces [forest-counts.txt](forest-counts.txt). [forest-search.py](forest-search.py) regenerates the forests. The condition is sufficient, so the search need not list every possible forest.
* The smaller six-port core inputs are in [fragments.g6](fragments.g6), the larger ones in [extra.g6.gz](extra.g6.gz). [sides.cpp](../../checks/sides.cpp) tests completeness by a double count using matching deletions from the verified quartic graphs. [link-replay.py](link-replay.py) checks [links.jsonl](links.jsonl). [extra-replay.py](extra-replay.py) checks the larger cases and exceptional attachments using [extra.jsonl.gz](extra.jsonl.gz) and [handles.txt.gz](handles.txt.gz). These programs reconstruct attachments, inspect paths and check the remaining edges. See also [extra-counts.txt](extra-counts.txt). The corresponding finders are [link-search.py](link-search.py), [handles.cpp](handles.cpp) and [extra-search.py](extra-search.py).
* [pole-replay.py](pole-replay.py) and [more-poles-replay.py](more-poles-replay.py) check the four-port constructions in [poles.jsonl](poles.jsonl) and [more-poles.jsonl](more-poles.jsonl). The finders are [pole-search.py](pole-search.py) and [more-poles-search.py](more-poles-search.py).
* [seven-replay.py](seven-replay.py) checks the seven-vertex routing words printed in the article. [seven-search.py](seven-search.py) regenerates the table. [marks.py](marks.py) compares edge partitions of the four-contact five-set from path extension and from all 243 transition words, testing every switching class. [costs.py](costs.py), [cut-costs.py](cut-costs.py) and [higher.py](higher.py) check numerical bounds and lists. The admissibility of the filters is a mathematical argument in the article.
* [colours.py](colours.py) checks the 85-vertex assignment and compares two counts on small graphs. [cycle.py](cycle.py) checks the six branch assignments and expansions of the gaps. [cubic.py](cubic.py) checks the seven local routings. [cumulant.py](cumulant.py) tests transfer arrays, traces and low-order values of the integer criterion. [splice.py](splice.py) enumerates partition polynomials at two roots, checks the graph in the zero example and checks its partition into two induced trees. The general polynomial and gluing identities have proofs in the text.
* The driver damages selected inputs to verify rejection, including an incomplete list of cores, a missing fallback, a damaged path, missing poles, an incomplete list of subcubic graphs and an invalid forest.

The prior results through order 26, the earlier signed atom tests and the extra smoothing check used in the signed assembly theorem are cited inputs. Their proofs, evidence and verification commands are in the [earlier study](https://github.com/nazeeh111/open-mathematics/tree/a22bb0c7f7170118d4a0e9976a86eefee90e29dc/problems/37-even-cycle-decompositions). The present archive contains the code and data necessary to verify the additional finite assertions.
