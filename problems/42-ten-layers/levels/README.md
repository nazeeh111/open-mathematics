# What the middle levels determine

On eighteen ordered wires the minimum sorting depth is still **10 or 11**. This directory studies how to recover comparison layers from a small set of observed executions, then search for a sorter consistent with those observations.

**Three distinctions matter.** A test is one binary input. An observation records all wire values after **each** layer on that test. A gate is active on a set of tests if it exchanges on at least one of them. A gate invisible on the observed tests may be needed on other inputs.

## Read one layer

![The same four-wire matching on 1100 and 0101](signals.svg)

Start by comparing wires 1 and 2 and wires 3 and 4. Of the six inputs with two zeros, only three different words remain. They are `0011`, `0101` and `1100`. Now suppose the next layer leaves the first two unchanged and sends `1100` to `0011`.

In the last experiment wires 1 and 2 lose ones. Wires 3 and 4 gain them. Both pairings seem possible until we look at `0101`. Comparing wires 2 and 3 would change it. This leaves exactly the matching shown.

The same reasoning works on any complete **level**, meaning all binary inputs with a given number of zeros. For each wire, list the tests on which it changes. The two ends of an active gate have the same nonempty list. In each group of equal lists there are at most two losses and at most two gains. To see this, start on a test in the list and exchange a zero and a one at a time until the input is sorted. At the first step out of the list, each pair in the group must stop exchanging. At the entrance to the layer at most one bit has risen and one has fallen. This follows because every earlier comparator is monotone and preserves the sum. Two pairs can stop together only by changing to `00` and `11`. The two equal bits in each pair then tell us the partners. The example above shows why two pairs can in fact share a list.

## How many tests suffice?

Each column before layer four depends on at most eight original inputs. To witness an exchange, keep the ones needed at its lower site and the zeros needed at its upper site. There are at most eight of each. Fill the other sites to obtain nine zeros. Every globally active gate in the first four layers therefore exchanges on at least one balanced input.

When the first layer is the nine adjacent pairs, the [list of 1,104 probes](balanced.txt) suffices for the same reconstruction. This is a statement about arbitrary openings. The first layer is given and the observations of layers two through four are used. Sorted inputs are implicit.

Each digit represents an adjacent pair after the first layer. The three digits `0`, `1` and `2` mean `00`, `01` and `11`. There are nine digits on each line. A layer-four exchange can be witnessed by requests involving at most four pairs for ones and four for zeros. The two sets can be enlarged to size four using previously unused pairs. Use `2` at an exclusively positive request, `0` at an exclusively negative one and `1` at a joint request. The supplied probes and the sorted balanced input cover all 15,876 ordered pairs of four-element sets. Both readers also verify that the probes connect to sorted inputs by steps changing at most one bit in each direction.

The probes identify the active comparisons. To establish sorting one must still check the remaining layers and the other inputs.

## Recover a sorter from a history

Observe one or more complete levels throughout a reference network. Keep the active gates at those levels. Determine which optional comparisons on the remaining sites never exchange in the observations. An optional gate can be useful only on inputs outside the observed levels.

For example, a gate may exchange on both eight-zero and ten-zero inputs while leaving every nine-zero input unchanged. The [five-layer example](two.txt) does exactly this on wires 9 and 10. There are just two activating inputs. All 18 bits are specified in each case.

[The completion algorithm](decomposition.py) decides the shared choices first. Within each interval of unobserved levels it tries matchings of the available wires. If two intervals both use a wire in the same layer, at least one must give it up. The program checks both possibilities. No additional comparator count limit is used.

For the 18-wire example it takes the balanced observations from [Bert Dobbelaere's 78-comparison network](../networks/18.txt). These force 60 comparisons. From the observations alone the algorithm finds [an 84-comparison sorter](rebuilt18.txt) of the same depth. A separate checker runs the original and reconstructed networks on all 262,144 binary inputs. Both retain the original output wires.

## Replay

Run the following from the directory containing `levels/` and `networks/`. The separate replay archive contains everything needed. Use Python 3.10 or later with assertions enabled. It needs no packages or internet access.

~~~sh
python3 -B levels/replay.py
~~~

A full run performs 25 checks. The optional command below records progress in a new file or resumes a run on the same files. Resumption trusts earlier local successes and repeats the most recent check. Use the first command for an independent recomputation.

~~~sh
python3 -B levels/replay.py --state levels.progress
~~~

The reference and reconstructed examples may also be tested directly.

~~~sh
python3 -B check.py 18 11 networks/18.txt
python3 -B check.py 18 11 levels/rebuilt18.txt
python3 -B check.py 17 10 levels/rebuilt17.txt
~~~

## What is exhaustive?

For the small census the first layer consists of consecutive pairs, leaving the last wire idle if necessary. The observed level has half the width in zeros, rounded down. A history records the state at every cut for each of these inputs. It is counted only if that level finishes sorted. The last column counts histories with at least one completion sorting all inputs.

| Wires | Depth | Schedules checked directly | Histories | Extendible |
|---:|---:|---:|---:|---:|
| 3 | 2 | 4 | 1 | 0 |
| 3 | 3 | 16 | 3 | 2 |
| 4 | 2 | 10 | 1 | 0 |
| 4 | 3 | 100 | 5 | 2 |
| 5 | 4 | 17,576 | 79 | 0 |
| 5 | 5 | 456,976 | 747 | 101 |
| 6 | 4 | 438,976 | 175 | 0 |

[One program](census.py) enumerates active histories, and [another](independent.py) counts them by enumerating the full products of matchings. The second program also checks the probe table and the seven-point configurations in the lower bound. The larger cases at widths 3 through 18 reconstruct examples from given observations. **There is no enumeration here of all ten-layer histories on 18 wires.**

The reference networks and their [license](../networks/LICENSE) are from [Bert Dobbelaere's tables](https://bertdobbelaere.github.io/sorting_networks.html). The 17-wire depth lower bound is due to [Ehlers and Müller](https://arxiv.org/abs/1501.06946). An eleven-layer construction was given by [Al-Haj Baddar and Batcher](https://doi.org/10.1142/S0129626409000092). AI assistance included independent reviews of the reconstruction, the small cases and the seven-point argument.
