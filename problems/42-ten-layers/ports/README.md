# Tests for the first and last layers

The depth of an 18-wire sorting network is still either 10 or 11. This directory contains checks for a general theorem about shallow networks and six proofs at smaller widths.

## Run the checks

From the problem directory or the root of the extracted replay archive, use Python 3.10 or later.

~~~sh
python3 -B ports/replay.py
~~~

The command needs only the Python standard library. For independent checking of the six proofs, use a new directory name with the optional command below. It produces matching DIMACS and plain LRAT files.

~~~sh
python3 -B ports/replay.py --emit formulas
~~~

The supplied checker verifies every proof from its regenerated clauses. Each addition has a list of earlier clauses that give a contradiction by unit propagation when the new clause is assumed false. Each proof ends with the empty clause.

## What the tests establish

* [Signed sums](affine.py) builds a different identity for each allowed change in a network's input-output table. For widths 2 through 6 the replay evaluates each identity on every input and checks every output coefficient as an integer. The signed sums include negative coefficients. They show why linear equalities cannot establish the desired depth lower bound. A physical sorter must use one sequence of matchings.
* [Opening and ending tests](profiles.py) checks membership in the image of two layers by tracing paths. It also minimizes the missed weight over endings in block form. In these endings, final comparators are adjacent and penultimate comparators join consecutive blocks. Every sorting completion has a representative in this form. For nonzero error the optimization is restricted to this form.
* [First matchings](first.py) groups inputs in two different ways. It can count the original binary inputs or count each distinct state after the first layer once. [The audit](audit.py) compares both counts against direct simulation. It checks all pairs of matchings at widths 3 through 6 and the stated first matching convention at width 7. For each width from 3 through 9 it enumerates block endings and compares the optimizer against direct weighted scores.
* [Dimension checks](dimensions.py) verifies the small rank computations used in the paper, including the boundary cases in the count 399,568 at width 18. The general proof is mathematical. The program does not build a matrix with one column for every 18-wire network.
* [The Boolean formula](formula.py) allows both opening rows to vary. It tests words at the cut after these two rows. An absent word can be excused only by an obstruction certified by the chosen opening. The positive checks assign every variable using [reference networks](../networks/) and run the [scalar checker](../check.py). The six LRAT files rule out depths 4, 4, 5, 5, 6 and 6 on 5 through 10 wires respectively. They do not exclude any ten-layer solution on 18 wires.

The files use zero-based indices internally. Bit zero is the first wire. Each line of a reference network uses one-based indices. On every pair, the smaller key goes to the lower index. There is no bound on size beyond disjointness in each row.

## Sources

The reference networks are from Bert Dobbelaere's [SorterHunter](https://github.com/bertdobbelaere/SorterHunter/tree/96e784d9736f0b83e18eec700bb753a74ec03fc6/Networks/Sorters) under its [MIT license](../networks/LICENSE). The lower depths are controls for previously known results. CaDiCaL 2.2.1 produced the proofs. The supplied files retain the ancestors of the empty clause and renumber their hints. They were checked by [the project's positive-hint checker](../lrat.py) and independently with the native LRAT checker. No SAT solver is needed for replay.
