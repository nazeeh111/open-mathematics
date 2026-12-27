# Certificates for the last two layers

Given a fixed prefix on ordered wires, [the producer](tails.py) finds two more layers or returns binary inputs proving no such ending exists. A positive result sorts on the original wires. A negative result applies to the supplied prefix. The unrestricted problem on eighteen inputs still has bounds 10 and 11.

## Reproduce the checks

Use Python 3.10 or newer. The scripts use the standard library. From the problem directory or the root of the extracted replay archive run

~~~sh
python3 -B boundaries/replay.py
~~~

[The replay](replay.py) closes the possible sets of output words under adding one comparison. It checks all 19,968 sets on two through six wires against direct enumeration of every pair of matchings. Of these, 1,300 admit a finish. It also checks a marked first matching on six wires followed by each of the 5,776 pairs of layers. The two projections give 1,081 different pairs of images. Of these, 34 have separate two-layer completions and no common completion.

[The three-layer tests](models.py) compare all normalized triples against direct simulation on every prefix image through five wires. They independently eliminate the middle row from the true triples and compare with the smaller formula. The last row is normalized to adjacent comparisons. Both earlier rows allow every matching, including the empty one.

## Use the checker

Prefix files have one layer per line. A blank line denotes an empty layer. Write each gate as a pair of one-based wire numbers separated by a comma, smaller index first. Separate gates with spaces. Gates in a layer may not share a wire.

~~~sh
python3 -B boundaries/tails.py 18 boundaries/eighteen.txt > result.json
python3 -B boundaries/certify.py 18 boundaries/eighteen.txt result.json
python3 -B boundaries/tails.py 18 boundaries/marked.txt --projections > joint.json
python3 -B boundaries/certify.py 18 boundaries/marked.txt joint.json
~~~

The optional projection mode requires the first layer to contain the pair of endpoints. It fixes a minimum at the first input and, separately, a maximum at the last. The program combines the two summaries before testing the last two layers. No catalogue of seventeen-wire networks is required.

A certificate contains `n` and exactly one of two fields.

* `rows` lists two matchings. [The independent checker](certify.py) checks the complete network on all binary inputs with bit-parallel arithmetic.
* `squares` lists at most $n+3$ quadruples of original inputs, encoded as integers with wire 1 in the least significant bit. In order, their images must be the bottom, two middle words and top of a square in the Boolean cube. Only these images need to form squares. The checker evaluates the listed inputs with scalar comparisons and detects a contradiction by reachability in the implication graph.

The new producer keeps one incident square at every varying wire, including on levels with a conflict. After removing sorted cut words and duplicates, the listed squares together use at most $n+21$ cut words. One preimage per such word suffices to rule out every pair of layers. The verifier also accepts the earlier format with up to $n+5$ squares.

The producer enumerates the prefix image and can take exponential time and space in the width. The negative checker only reads the prefix and the short certificate. It need not enumerate that image.

## Eighteen wires

* [The eleven-layer prefix](eighteen.txt) is a deliberately incomplete network. It has 38 output words. Exactly 14 are needed in a smallest subset admitting no two-layer finish. [The square certificate](eighteen.json) is a different representation of failure. Each square lists four inputs. [The construction](family.py) checks the 14 disjoint groups and the 11,552 pairs of rows remaining after the forced adjacent comparisons. Appending [three layers](finish.txt) sorts.
* [The marked prefix](marked.txt) comes from the first 27 rows of [the earlier projection example](../networks/pinpairs18.txt) by moving its first pair to the endpoints and tracking wire orientations. Each pinned image has a two-layer completion. [Four squares](marked.json) refute a common one.
* [The reference sorter](../networks/18.txt) is Bert Dobbelaere’s 78-comparison, eleven-layer upper bound. [A computed finish](reference.json) works after its first nine layers. The replay tests both endings, as well as the fourteen-layer construction, with the parent [scalar checker](../check.py). The parity lists in the 38-word construction each use [the nine-wire sorter](../networks/9.txt). The reference files follow the [SorterHunter license](../networks/LICENSE).

## Three remaining layers

[The formula generator](three.py) writes DIMACS to standard output. The prefix is a text file in the same format.

~~~sh
python3 -B boundaries/three.py 18 boundaries/eighteen.txt > full.cnf
python3 -B boundaries/three.py 18 boundaries/eighteen.txt --eliminate > reduced.cnf
~~~

Each comment identifies a variable by its number, row and two one-based ports. Row U is the first new row, V the second and F the last. In U, equal ports indicate an idle. In V and F an unused wire is idle. In the reduced formula the V variables are absent. Once U and F are chosen, V can be built by comparing the two changing ports of every surviving square on a level left uncovered by F. Repeated demands for the same pair use one comparator. The generator has no size bound. A DIMACS file by itself gives no exclusion.
