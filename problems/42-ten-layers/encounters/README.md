# First encounters and central restrictions

These programs give a second computational route to the known lower bounds
$D(11)\ge8$, $D(13)\ge9$ and $D(17)\ge10$. The bounds are due to
[Bundala and Závodný](https://arxiv.org/abs/1310.6271) and
[Ehlers and Müller](https://arxiv.org/abs/1501.06946).
The method at width 17 proves a stronger statement for a prescribed set
of binary inputs. Width 18 still has lower bound 10 and upper bound 11.

## Replay

From this directory in the checkout, including the parent’s
[`check.py`](../check.py), [`prefixes.txt`](../prefixes.txt) and [network files](../networks/), run

```sh
python3 -B replay.py
```

Use Python 3.10 or later with the standard library, including `lzma`,
and a C++17 compiler (`c++` by default, or set `CXX` to its executable).
The replay uses a temporary build directory and requires no solver or
network access. There is no limit on the number of comparisons.
To check just the small exclusion trees from widths 3 to 9, run
`python3 -B branch.py`. To check the limitation at width 18, run
`python3 -B limit.py`.

## What is checked

* [`encounters.cpp`](encounters.cpp) enumerates active circuits. It projects
  each successive square of binary words through the prescribed inputs of
  the search and branches on the first comparison of the two positions
  where the extreme words differ. A leaf represents all matchings of the
  remaining legal, inactive comparisons. [`audit.cpp`](audit.cpp)
  enumerates by presence or absence of an available exchange, retesting
  the same word. It checks each resulting circuit on the full cube.
* [`branch.py`](branch.py) reads the compressed preorder streams in
  [`proofs/`](proofs/). A node supplies one unsigned little-endian
  two-byte test word with the first wire in the least significant bit.
  The checker reconstructs every child using only scalar simulation.
  The successful replay includes 92,310 leaves at width 9 and depth 6.
* [`centres.py`](centres.py) keeps the full centre circuits at widths
  6 and 7, including inactive comparisons. It checks the possible
  incidences with the exterior positions. For 11 wires none survive.
  For 13 wires [`arms.py`](arms.py) regenerates 356 patterns and their
  8,597-node refutation forest. The independent scalar checker verifies
  the tests, the permitted gates and every branch of each tree.
* [`diagrams.py`](diagrams.py) enumerates 300 openings of an active
  nine-wire centre. The two C++ enumerators must give the same sets of
  seven-layer circuits for every opening. [`support.py`](support.py)
  checks the labelled counts both with and without inactive comparisons.
  It bounds the number of exterior inputs that can be served one at a
  time, allowing inactive gates to behave more freely on each test.
  [`forward.py`](forward.py) checks the resulting deletion masks in
  the opposite direction. The largest value of the relaxed bound over
  7,836 circuits is five. A nine-layer sorter on 17 wires would need eight.
* [`fibres.cpp`](fibres.cpp) checks the exact words allowed after two
  layers. For a fixed middle word, each directed path of eligible
  transfers contributes at most one change. The product formula agrees
  with direct simulation on 13,320 small cases and 2,410 colourings
  of the 411 listed 18-wire openings. In 2,004 colourings some output
  words fail the original first-layer inequalities. The 17-wire proof
  uses a subset that is present for every opening.
* [`positive.py`](positive.py) follows the actual paths in known sorters
  for each permitted alternating colouring of the first two layers.
  The parent checker verifies the constructions on 11, 13, 17 and 18
  wires, including the 73-comparison sorter by Doğaç Eldenk and the
  earlier 74-comparison sorter, both of depth 10. The gate lists come
  from [Bert Dobbelaere’s tables](https://bertdobbelaere.github.io/sorting_networks.html).
* [`exterior18.txt`](exterior18.txt) is a **counterexample to sufficiency**
  of the single exterior tests. With centre wires 5 through 13 it sorts
  all 512 basic words at the cut and all 1,152 words with one exterior
  change. Among the 1,280 words with two exterior changes, 44 fail.
  The ten layers fail on 7,363 of the 262,144 original binary inputs.
  The [11-layer sorter](../networks/18.txt) passes all 262,144.

The proofs rely on finite enumerations, the coverage arguments in the
paper and the implementations. The two enumerators share the list of
openings. Agreement checks the enumeration conditional on that list.
No classification of the eight-layer centres needed at width 18 is claimed.
