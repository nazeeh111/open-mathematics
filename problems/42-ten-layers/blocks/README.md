# Sorting eighteen inputs in three groups

**The unrestricted depth is still either 10 or 11.** There are two ways to impose a condition on groups. They have different answers.

| Condition | Minimum depth | Example |
|---|---:|---|
| Two independently sorted lists, with merging allowed to start early | 11 | [Two lists of nine](../networks/merge18.txt) |
| Three independently sorted lists, with merging allowed to start early | 11 | [Three lists of six](eighteen.txt) |
| Three ordered colours, with unequal colours at every comparison before the final five layers | 13 | [Eight such layers, then five more](strict.txt) |

The first two minima are over all partitions into the indicated number of nonempty lists. A particular list size can be more restrictive. The condition in the last row asks for **one** assignment of three colours. The assignment follows the values through the gates. It need not divide the wires into contiguous groups.

In addition, a ten-layer sorter would have to compare equal colours at least twice in its first five layers on **every** three-colour assignment. The [five-layer example](one.txt) meets the previous bounds on how many independent inputs can pass through each layer. It nevertheless fails this test.

## Reproduce the calculations

Use Python 3.10 or later and a C++17 compiler with the GCC or Clang bit-count builtins. The default compiler is `c++`. To override it set `CXX`. Run from the problem directory or from the root of the extracted replay archive.

```sh
python3 -B blocks/replay.py
```

The default run computes everything afresh. No network connection, SAT solver, external proof file or third-party Python module is needed. The programs use a temporary executable for each native calculation. The included code under `five/` implements the last five layers. The independent scalar checker is `check.py`.

The slowest part is usually the independent Python verification of the merging cases. To resume on a trusted machine, run the following command again with the same progress file.

```sh
python3 -B blocks/replay.py --state blocks.progress
```

Use a new filename for the first run. A checkpoint saves the number of completed Python cases and a digest of the relevant source and data files. The last recorded case is repeated on resume. Earlier recorded Python cases are trusted. The native calculations and all enumerations run afresh. Use the default command for independent verification of a downloaded copy.

These separate commands check just the constructions. The numbers after the script name are width and depth. On each line of a network, `i,j` compares wires numbered from one and sends the minimum to wire `i`.

```sh
python3 -B check.py 12 8 blocks/twelve.txt
python3 -B check.py 18 11 networks/merge18.txt
python3 -B check.py 18 11 blocks/eighteen.txt
python3 -B check.py 18 13 blocks/strict.txt
python3 -B blocks/colours.py blocks/one.txt
```

The last command searches for a three-colour assignment with fewer than two equal comparisons in the first five layers. It accepts another opening in the same format. An inconclusive result says nothing about completing that opening.

## When can a merger start?

A local sorter owns each of its outputs until the last local comparison on that wire. Starting with the next layer the merger may use that output. The [12-wire example](twelve.txt) starts merging the two ends of four-wire blocks at layer three, while the middle two positions in each block are still being sorted. The 18-wire construction starts merging at layer four.

For large blocks take a key from the last local comparison. If the block has size $g$, varying the other keys gives $19-g$ possible final positions. The number of reachable positions can at most double per remaining layer. The published bounds for sorting a block of at least nine inputs therefore imply an overall depth of at least eleven. This handles every division into two lists.

Seven three-list sizes remain when every block has at most eight inputs. Only one block can have fewer than five inputs. No useful contact between blocks is possible before layer four. Give the local sorters already sorted inputs. The first two possible merger layers are four and five. Their pairs must touch certain smaller lists, or the network would have to merge one of eight impossible list sizes in the final five layers.

[merger.py](merger.py) enumerates the two early layers, using one bit for each possible second matching. [contacts.py](contacts.py) independently branches on an edge required to connect two free intervals. Both keep idle sites and compare the *identities* of the schedules. At widths twelve and eighteen the counts are as follows.

| Lists | Schedules left to test |
|---|---:|
| 4, 4, 4 at width twelve | 38 |
| 2, 8, 8 or 3, 7, 8 | 0 each |
| 4, 6, 8 | 212 |
| 4, 7, 7 or 5, 5, 8 or 5, 6, 7 | 0 each |
| 6, 6, 6 | 36 |

The width-twelve check retains the actual construction. At width eighteen all 248 possibilities fail. The eight smaller list problems and all 248 remaining schedules are checked by both [C++](../five/cover.cpp) and [Python](../five/support.py). Both implementations also rule out five layers after a single comparison on seven inputs. Two prescribed pairs on seven inputs give a positive control.

Each row of [certificate.json](certificate.json) records the list sizes, two matchings, count of cut words, count of local choices for the second unknown layer, successive counts of records, and first contradiction with its position. Letters encode partners starting with A for wire one. A wire naming itself is idle. A wire contradiction means that no option remains there. A boundary contradiction means that a pair of neighbouring wires is required and forbidden at once. Each count and contradiction is recomputed.

## Why unequal colours matter

Follow the colours by giving each input a distinct label in colour order. The comparisons can be redrawn on those labels without changing the sorting problem. Until a comparison sees equal colours there is no comparison inside a colour group. Each group would then have to sort internally in the remaining five layers. This forces three groups of six.

Consider one zero among five ones in the middle group. It can move to the lower group only when its position is idle in the internal sorter of the middle group. At such a time there must also be an available position in the lower group. A successful exchange must leave that group correctly sorted at the end. Reversing order and complementing bits gives the corresponding test for a single one.

[routes.py](routes.py) enumerates the internal networks by intersecting sets of successful two-layer endings. It simulates an external change on all binary inputs in parallel. [routes.cpp](routes.cpp) enumerates the networks by reverse images and tests changes on individual inputs. Both produce [profiles.txt](profiles.txt). Each string of 32 digits reports the largest possible set of input positions for every choice of available times. Entry zero corresponds to no time. Time $t$ contributes $2^{t-1}$ to the index. Each vector belongs to one fixed internal sorter.

The two calculations recover 7,470 schedules on six unrestricted inputs and 15,456 schedules when the first two inputs are already ordered. A single equal comparison in the opening is therefore included. For seven strict layers the last check concerns 90 middle schedules. C++ puts each in the same labelled form. Python follows pairs of exceptional bits directly through every schedule. None permits a seven-layer strict opening. The [13-layer construction](strict.txt) attains eight strict layers.

## Scope and credit

Thresholding commutes with minimum and maximum. An inversion between two distinct output values survives a threshold separating them. Binary testing is therefore sufficient. Every construction is checked on the original wires. There is no extra limit on comparisons.

The bounds on ordinary sorting depth are due to earlier work, including [Bundala and Závodný](https://arxiv.org/abs/1310.6271), [Ehlers and Müller](https://arxiv.org/abs/1501.06946) and [Al-Haj Baddar and Batcher](https://doi.org/10.1142/S0129626409000092). The two-list witness and the five-layer test come from the earlier work in this project. The three-list witnesses and the example with eight strict layers were constructed for this calculation. The arguments and programs were developed with AI assistance. Separate implementations check the finite steps described above. No external peer review or proof-assistant verification is claimed.
