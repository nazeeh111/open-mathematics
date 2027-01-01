# Run the decision tree learners

Start with Python 3.10 or later in this directory. All the Python files use the standard library. The [paper](../repeat.pdf) gives the assumptions and asymptotic bounds. The [verification record](../verification.md) distinguishes runs on small inputs from guarantees for random samples.

## Reproduce the five votes

```bash
python3 -B check_ballots.py
```

The program gives [the example learner](popular.py) all 32 labeled ballots, with the same budget of 20 leaves each time. It fits a new tree at each cutoff. It compares the written trees, all predictions and the diagram with the data used by the [interactive guide](https://nazeeh111.github.io/research/decision-tree-learning/repetition/). The flag `--write` regenerates [trees.js](../votes/trees.js) and [ballots.svg](../votes/ballots.svg).

| Minimum share of deciding ballots | What the tree does | Mistakes out of 32 |
| --- | --- | ---: |
| Half | Ask A alone | 10 |
| Quarter | Take the majority of A, B and C | 6 |
| Eighth | Take the full majority | 0 |
| No share test | Take the full majority | 0 |

The first three runs deliberately change the share required by the second test. The fourth uses the paper’s parameters. In all four runs a question must also have sufficient influence among ballots reaching it.

## Choose a learner

All return ordinary trees. An input word is a nonnegative integer with the first variable in the low bit. An internal node `(bit, low, high)` tests the single-bit mask `bit`. Use the right child if `word & bit` is nonzero. Leaves are 0 or 1. Every copy counts.

| Starting information | Method | Implementation |
| --- | --- | --- |
| Labeled uniform examples of a unate target, or a Boolean oracle and uniform inputs | Two tests per proposed question, with a cap on the total number of partial assignments. Section 2. | [Guide](popular.md) · [Code](popular.py) |
| Same choices of access, with fewer examples | Use a fresh batch to correct the previous tree. Rank partial assignments early and questions late. Section 6. | [Worked OR example](votes.md) · [Code](votes.py) |
| An increasing oracle and bounds on leaf count and repetitions | Form groups from opposite certificates. Optimize with the original leaf budget. Section 8. | [Two blocks of four](missing.md) · [Code](missing.py) |
| An increasing oracle and bounds on how many copies a pair can encounter, or how many earlier questions it can omit | Optimize several questions at a time. Section 9 gives approximate and exact objectives. | [Guide](batches.md) · [Code](batches.py) |
| An increasing oracle and the dimension alone | Keep evidence of failed comparisons. Try successively larger bounds until an exact solution succeeds. Section 10. | [Guide](forget.md) · [Code](forget.py) |

**Unate** means that complementing some fixed variables makes the rule increasing. The learner need not know which ones. The first two methods receive a size bound, a bound on the number of occurrences of any variable in the entire hidden tree, and a rational error tolerance. For an arbitrary Boolean oracle each sampled center and its neighbors must all be labeled. The examples-only methods never request extra labels.

The theoretical sample schedules can be very large. The scripts accept small explicit batches to make each decision inspectable. A complete truth table gives exact probabilities. A short batch illustrates an operation and has no general error guarantee. The deterministic oracle methods include their own query schedules.

## Repeat the checks

In Bash, keep Python assertions enabled and run

```bash
set -eu -o pipefail
for file in check_*.py; do
  python3 -B "$file" | cmp - "${file%.py}.txt"
done
node ../votes/check.cjs
```

Each suite has an adjacent text file with its expected output. The last command needs Node.js and checks all four trees and the controls. To see how the proof counts histories, start with the [four-set example](transport.md) and its [exact arithmetic](check_transport.py). The [verification record](../verification.md) maps every suite to its claim.
