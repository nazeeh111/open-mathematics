# Independent inputs through three and four layers

On eighteen ordered wires, consider networks in which one can fix ten
inputs to binary constants so that the other eight never meet one another
during the first four layers. **The minimum depth in this class is eleven.**
The first matching may be incomplete. The result is also sharp with a
perfect first layer and a connected graph of comparisons after layer four.

With a perfect first layer, a second class also has minimum depth eleven.
Here nine variables can survive the first three layers without meeting.
An independent [construction and replay](third/) cover this condition.
The two examples separate the two classes. The unrestricted minimum
is still either ten or eleven.

## Replay

Use Python 3.10 or later with the standard library and a C++17 compiler.
The default compiler is `c++`. To choose another compiler, set `CXX` to
its executable. From the problem directory or the extracted small archive run

```sh
python3 -B routing/replay.py
```

From inside this directory, `python3 -B replay.py` is equivalent.
The full replay includes both calculations. Use `python3 -B replay.py --four`
for just the four-layer test or `python3 -B third/replay.py` for just
the three-layer test.
The replay compiles in a temporary directory. No external SAT solver, network
connection, catalogue of sorters or bound on the number of gates is used.
Run `python3 -B witness.py` and `python3 -B third/attain.py` for the two upper bounds. The one-based
[example](example.txt) also works with the parent directory's independent
scalar checker, using `python3 -B check.py 18 11 routing/example.txt`
in a checkout or the extracted archive.

## The four-layer certificate

* [tests.py](tests.py) compares ternary propagation with single-input
  changes in both directions on 81,000 small cases. It also checks
  positive instances with one prescribed maximum on 3, 5, 7 and 9 wires.
  [witness.py](witness.py) checks the 11-layer example on all 262,144
  inputs, the graph of the opening and the full map of the 256 inputs
  of the free subcube.
* [basis.py](basis.py) enumerates all first two active matchings of the
  centre modulo permutations. It keeps idle wires. [verify.cpp](verify.cpp)
  reads one tree for each case and recomputes every branch by simulating
  one input on the compulsory comparisons. At a positive leaf it tests
  all required words and verifies that every still available comparison
  is inactive. [generate.cpp](generate.cpp) uses a different algorithm,
  based on first encounters. Regenerating the files must also give the
  same bytes after decompression.
* [contacts.py](contacts.py) propagates possible losses of a bit backwards
  through a circuit. [independent.py](independent.py) propagates them
  forwards on explicitly generated inputs. They must agree on every
  marked list with its sign and neighbour set. Both compute the maximum
  number of additional positions up to six and the labels possible at
  six. They use different representations for the slot capacities.
* The last tree allows a fifth exterior change conditional on the first.
  It corresponds to changing both original inputs of one merger. Dropping
  that change would invalidate the last exclusion.

| Forest | Roots | Nodes | Dead ends | Positive leaves |
|---|---:|---:|---:|---:|
| [core](proofs/core.xz) | 178 | 403,121 | 150,684 | 761 |
| [pair](proofs/pair.xz) | 5,576 | 83,474 | 35,500 | 3,744 |
| [ordered](proofs/ordered.xz) | 12,192 | 1,564,280 | 722,072 | 0 |

## Four-layer certificate format

Decompress each XZ file once. There is no header. The trees are concatenated
in the order constructed in [replay.py](replay.py). Each node is a two-byte
little-endian integer in preorder. A value of 65535 requests a positive
leaf check. Every other value is a binary test with the first wire in the
least significant bit. The checker derives the number of children.
A failed word with no optional exchange closes a branch. If the compulsory
comparisons already sort the word, a child rejecting every optional
exchange is needed as well. The verifier rejects missing or trailing data.

The text lines supplied to the two C++ programs are regenerated locally.
The code of a layer gives the zero-based partner of each wire, with the
wire itself denoting an idle position. A line with no exterior positions
fixes the first two active layers including their idle positions. Other
lines fix the active six-layer centre on its pure test. Additional
comparisons invisible on this test remain possible. The two integers
after the code give the left and right exterior counts, followed by the
neighbour masks from the centre outwards on each side, left block first.
With five on one side the fifth can change only if the first also changes.

## Provenance

The method builds on the [first-encounter computation](https://github.com/nazeeh111/open-mathematics/tree/f38b6f9518d238fa280ec1c8575ef08add473d28/problems/42-ten-layers/encounters).
The upper example is obtained from the [two-block example](https://github.com/nazeeh111/open-mathematics/blob/f38b6f9518d238fa280ec1c8575ef08add473d28/problems/42-ten-layers/networks/merge18.txt)
by interchanging the input labels 3 and 16, untangling, and comparing
these two otherwise idle first inputs. The general eleven-layer bound
is due to [Al-Haj Baddar and Batcher](https://doi.org/10.1142/S0129626409000092).
[Ehlers and Müller](https://arxiv.org/abs/1501.06946) proved the lower
bound of ten via seventeen inputs. The calculations here were developed
with AI assistance. The independent checks are separate implementations.
