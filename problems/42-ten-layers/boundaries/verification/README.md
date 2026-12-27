# Checking the ending formula at solved widths

These six controls recover known minimum depths. They exercise the formula while all comparisons between the first row and the last two rows are variables. No solver is needed for verification. Use Python 3.10 or later in the problem directory or the root of the extracted verification archive.

~~~sh
python3 -B boundaries/verification/replay.py
~~~

The [generator](compact.py) takes each sample in [the case list](cases.json) as the word after a first layer of adjacent pairs starting at wire 1. An odd last wire is idle. This normalization preserves existence. Complete the first matching, since the original sorter still sorts after precomparing unused inputs. Relabel its pairs to consecutive positions. At every reversed comparison exchange its output labels and keep the comparison ascending. The final label map must be the identity since the new ascending circuit fixes a strictly increasing input. Every sample is checked to be fixed by the first row, so it is reached on itself.

The unknown layers up to the cut have all pairs and idles. An exactly-one choice per wire with a shared variable for each pair defines a matching. In each sample the leading zeroes and trailing ones are fixed. The active portion receives the minimum or maximum of the selected inputs. The two extra implications per bit express that a rise needs a smaller-index partner and a fall needs a larger-index one. At the cut the two-layer formula tests the four positions at each uncovered boundary. See [the formula for a given prefix](https://github.com/nazeeh111/open-mathematics/blob/cad461790b5b32e4b0dd25dcb30bee587d893939/problems/42-ten-layers/boundaries/windows.py) and its [guide](https://github.com/nazeeh111/open-mathematics/blob/cad461790b5b32e4b0dd25dcb30bee587d893939/problems/42-ten-layers/boundaries/README.md).

The negative checks use only necessary clauses for the listed samples. Any sorter of that depth would satisfy every clause. The positive controls give the variables concrete values from [the reference sorters](../../networks/) one layer deeper, and test every nontrivial first-row output. The scalar checker also verifies each sorter on all original binary inputs. The reference networks are credited to Bert Dobbelaere and distributed under the [SorterHunter license](../../networks/LICENSE).

| Wires | Excluded depth | Samples | Variables | Clauses | LRAT additions |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 4 | 12 | 71 | 475 | 30 |
| 6 | 4 | 20 | 120 | 991 | 92 |
| 7 | 5 | 34 | 392 | 5,369 | 717 |
| 8 | 5 | 39 | 459 | 6,864 | 696 |
| 9 | 6 | 86 | 1,665 | 33,469 | 12,967 |
| 10 | 6 | 89 | 1,683 | 35,708 | 9,594 |

The refutations were produced with [CaDiCaL](https://github.com/arminbiere/cadical) 2.2.1 and pruned to the dependencies of the empty clause. The [checker](../../lrat.py) verifies only positive unit-propagation hints. Each new clause follows by assuming its literals false and reaching a contradiction through the specified earlier clauses. Plain files for an independent checker can be obtained with `--emit DIRECTORY`, where the directory must be new.

The bounds at these widths were already known. These tests do not settle the ten-layer problem at width eighteen.
