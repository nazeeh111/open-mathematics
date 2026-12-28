# How many inputs test every two-layer ending?

Take any opening of a sorting network. A **test set** is a selection of binary inputs that lets us check any proposed ending. If two more layers finish the sort on those inputs, the same two layers finish it on every input.

| On 18 wires | No pair of layers works | A pair of layers works |
|---|---:|---:|
| Most tests ever needed | **17** | **21** |
| Reference opening | First 8 layers | First 9 layers |
| Fewest tests for that opening | **3** | **10** |

The first row gives sharp bounds over openings of **arbitrary depth**. The last row concerns one specific [11-layer network](../networks/18.txt) from [Bert Dobbelaere's tables](https://bertdobbelaere.github.io/sorting_networks.html#N18L78D11). The unrestricted minimum depth on 18 wires is still **10 or 11**. The reference uses 78 comparisons. The model allows any number consistent with disjoint pairs in each layer.

## A proof in three inputs

Read the bits from wire 1 to wire 18. The input number uses wire 1 as its least significant bit. After the first eight reference layers, the following words have nine leading zeroes and two trailing ones. The table shows the seven bits in between.

| Input | Wires 10–11 | Wires 12–13 | Wires 14–16 | Required at 12–13 |
|---:|:---:|:---:|:---:|:---:|
| 217281 | 11 | **00** | 111 | 11 |
| 205216 | 00 | **10** | 111 | 01 |
| 99458 | 00 | **10** | 110 | 00 |

The middle word has only one inversion, so wires 12 and 13 must meet. The first word needs two ones on that pair. Both wires must receive the larger value in the other layer. Neither can send a one away in that layer. Comparing them to one another also preserves their sum. The last word needs its one to leave the pair. This is impossible.

Three is the smallest possible obstruction. One layer can sort any one binary word by pairing misplaced zeroes and ones. The second can sort another while preserving the first.

## Replay

Use Python 3.10 or later with assertions enabled. Run from the problem directory or from the root of the extracted archive. The programs need no network access or third-party packages.

~~~sh
python3 -B tests/replay.py
~~~

* [positive.py](positive.py) checks every two-layer ending on four wires and the positive construction on all binary inputs at widths 6 through 18.
* [negative.py](negative.py) constructs the negative images for widths 8 through 18 and checks all witnesses obtained by omitting one necessary test. Each example can be finished on every individual extreme restriction. The restrictions do not admit a common ending.
* [unrestricted.py](unrestricted.py) decides whether any two layers sort a given list of binary words. Its comparisons can join arbitrary positions. The checks on widths 3 and 4 compare its answers against direct enumeration of both matchings.
* [minimum.py](minimum.py) finds a smallest test set. It keeps concrete endings that have failed at least one word. Each new sample must hit all their failure sets. The search stops when the sample rules out every incorrect ending.
* [reference.py](reference.py) checks the [numerical certificate](reference.json) without importing any of the search programs. It enumerates all 232 and 140,152 first matchings on the relevant intervals. For each one, a recurrence covers all final matchings. Run this check alone with `python3 -B tests/reference.py`.

After the ninth reference layer, 16 nonsorted words remain. Exactly 1,982 of their subsets are test sets. There are 88 sets of size 10. None is preserved by reversing the wire order and complementing every bit. The smallest sets with that symmetry have size 11, and there are 22 of them.

## Try another opening

~~~sh
python3 -B tests/minimum.py 18 networks/18.txt --layers 8
python3 -B tests/minimum.py 18 networks/18.txt --layers 9
~~~

Use one line per layer, with space-separated pairs such as `2,5`. The smaller value goes to the smaller index. A blank line is an idle layer. Omit `--layers` to use the whole file. The program accepts widths 1 through 18.

The result lists the minimum, the original inputs, their words at the cut and one completion if it exists. A null ending means the supplied opening has no two-layer completion. The number of counterexamples counts the search history. The certificate uses a separate list of endings to check the full classification after layer nine.

For a resumable run add `--state my-tests.json` with a dedicated path. Run the same command again after interruption. The program validates the stored width, opening and counterexamples. The checkpoint is updated after each new counterexample. The search is finite but can take considerable time and memory on large images. An interrupted run gives no verdict.

The input network is reproduced under its [original license](../networks/LICENSE).
