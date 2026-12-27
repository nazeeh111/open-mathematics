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

## Learning from failed completions

[The query procedure](learn.py) proposes endings to a verifier. A negative reply must supply a failing original binary input. It takes at most $2n+1$ such queries and $O(n\log n)$ individual evaluations of the prefix to find an ending or return a square certificate. The sample verifier keeps the full truth table in bit columns, so its cost is exponential in $n$. The learner itself accepts a point evaluator and a separate verification callback.

[The transfer procedure](conditions.py) turns a failed completion into a condition on any prefix of the same width. It needs at most $n+1$ tests. It is valid to reject another prefix when all the tests hold there. The condition need not recognize every failure.

~~~sh
python3 -B boundaries/learn.py 18 boundaries/eighteen.txt > sample.json
python3 -B boundaries/certify.py 18 boundaries/eighteen.txt sample.json
python3 -B boundaries/conditions.py 18 boundaries/marked.txt > rule.json
python3 -B boundaries/conditions.py 18 boundaries/marked.txt --check rule.json
python3 -B boundaries/query_tests.py
~~~

A `vary` record gives a one-based position and one or two original inputs. On each input the cut bit at that position must disagree with the sorted bit. The observed change forces variation on all intervening levels up to the sorted boundary of the wire. At most one level in that interval can be left to the penultimate matching alone.

An `equal` record gives a zero count $k$ and two input and offset pairs $(x,a),(y,b)$. Count positions from one. On input $x$, the cut bits at positions $k-a$ and $k+1+a$ must agree. On input $y$ the cut bits at $k-b$ and $k+2-b$ must agree. Offsets are zero or one. Treat imaginary positions $0,n+1$ as constant zero and one respectively. These two equalities exclude both ways to match the two positions on each side, forcing the final comparison at $k$. The checker verifies the tests and the contradiction among the boundary choices.

## A smaller formula for two layers

[The formula generator](windows.py) has $3n-4$ variables for the two layers. The formula uses one or two literals per clause when the prefix is known. Use

~~~sh
python3 -B boundaries/windows.py 18 boundaries/eighteen.txt > two.cnf
~~~

Here $F_k$ selects the final adjacent comparison at boundary $k$. At a boundary left uncovered, $T_k$ selects a pairing of the two positions on each side, and $R_i$ authorizes wire $i$ as the lower port of a pair if true and the higher port if false. The active pairs give the first of the two layers. Free choices can produce more than one model for the same ending.

[The tests](query_tests.py) verify the query and transfer procedures on every reachable input-to-output map through five wires and one actual map per reachable image on six wires. Each condition is checked against every successful map in that test. For each image, the test also compares the allowed choices of final boundaries with those obtained by projecting every successful ordered pair of matchings onto the adjacent part of its last layer. The reference enumeration includes arbitrary long final comparisons. Neither the procedure nor the certificates impose a size cap.

## Three remaining layers

[The formula generator](three.py) writes DIMACS to standard output. The prefix is a text file in the same format.

~~~sh
python3 -B boundaries/three.py 18 boundaries/eighteen.txt > full.cnf
python3 -B boundaries/three.py 18 boundaries/eighteen.txt --eliminate > reduced.cnf
~~~

Each comment identifies a variable by its number, row and two one-based ports. Row U is the first new row, V the second and F the last. In U, equal ports indicate an idle. In V and F an unused wire is idle. In the reduced formula the V variables are absent. Once U and F are chosen, V can be built by comparing the two changing ports of every surviving square on a level left uncovered by F. Repeated demands for the same pair use one comparator. The generator has no size bound. A DIMACS file by itself gives no exclusion.
