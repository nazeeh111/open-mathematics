# Run the fits

[Illustrated paper](../precision.pdf) · [Worked example](../) · [Verification](../verification.md)

Use Python 3.10 or newer. Run from this directory in a checkout with [the shared code](../../repetition/code/) present. No third-party Python packages are needed. Leave assertions enabled.

## Eight people vote

[phase_fit.py](phase_fit.py) is a deterministic learner **given the promise that the target is increasing**. It receives the dimension, a leaf bound, a positive rational error tolerance less than one, and a function that returns a label for a chosen word. The constant and flip estimates come from membership queries. On small cubes the implementation can enumerate all completions in place of a longer finite field sample. The cache limits actual calls across all rounds.

```python
from fractions import Fraction as Q
from phase_fit import learn, predict

def rule(word):
    either = bool(word & 3)
    both = (word & 12) == 12
    vote = (word & 112).bit_count() >= 2
    return int(either if either == both else vote if either else bool(word & 128))

def test(cutoffs):
    trees = []
    result = learn(8, 28, Q(1,128), rule, t=2, stress=cutoffs, record=trees.append)
    assert not result.capped
    print("membership queries", result.query_count)
    for tree, count, (size, depth) in zip(trees, result.states, result.depths):
        if count:
            misses = sum(predict(tree,x) != rule(x) for x in range(256))
            print("faces", count, "leaves", size, "depth", depth, "mistakes", misses)

test((Q(1,4), Q(1,32)))
test(None)
```

The first run changes the mass and influence cutoffs to illustrate what can happen if refinement has more work to do. It processes 261, 678 and 120 faces, and makes 56, eight and zero mistakes. The second uses the proof settings, processes 4,752 faces and has no mistakes. Each asks for 74 labels. A final unchanged pass has no new faces.

A word is an integer mask with voter A in the low bit. Each internal node is a triple of a one-bit mask, a low child and a high child. A leaf is 0 or 1. Set `t` to the number of accuracy bits per round. Omitting it gives the rounded-up square root of the accuracy length. Leave `stress` unset to retain the theorem settings.

## Uniform examples with unknown reversals

[local_lists.py](local_lists.py) implements the separate search in Section 6. A price budget describes which faces to keep. The following example uses a five-vote majority after reversing the first and third votes. The learner receives labels, with neither the signs nor the rule supplied.

```python
from fractions import Fraction as Q
from random import Random
from local_lists import Sample, fit, predict

rng = Random(12345)
def rule(x):
    return int((x ^ 5).bit_count() >= 3)

words = [rng.randrange(32) for _ in range(4096)]
obs = Sample(5, [(x, rule(x)) for x in words])
result = fit(obs, 20, Q(1,8), 48)
assert all(predict(result.tree, x) == rule(x) for x in range(32))
print(result.leaves, "leaves")
```

This particular sample gives 20 leaves and no full-cube mistakes. The sample size and budget here are for this test. The theorem gives a sufficient number of examples and assumes a suitable path description bound. The example code uses recursive output reconstruction and is intended for small instances.

## Replay the tests

```bash
set -eu
set -o pipefail
for f in test_phase_fit.py check_*.py
do
    python3 -B "$f" | diff -u "${f%.py}.txt" -
done
node ../votes/check.cjs
node ../votes/draw.cjs
```

Use Bash or Zsh so the interpreter exit status is checked. All expected output is in this directory. The Node tests use only built-in modules.

| Program | Independent comparison or finite calculation |
| --- | --- |
| [test_phase_fit.py](test_phase_fit.py) | All 199 increasing functions through four variables, with the exact minimum budget. Majority and disjoint terms on larger inputs. |
| [check_votes.py](check_votes.py) | Learns the four displayed trees, counts 1,024 predictions, checks every map cell and compares [the tree data](../votes/trees.js) byte for byte. Use `--write` to regenerate. |
| [check_field.py](check_field.py) | All 8,192 parities and 1,594,323 faces of a 13-dimensional test for the field construction. |
| [check_phases.py](check_phases.py) | Phase descriptions, possible coin paths, omitted tests and fits with nonzero loss. |
| [check_ladder.py](check_ladder.py) | Switch estimates, paired errors and majority streams for the lower bound on this search. |
| [check_schedule.py](check_schedule.py) | Pivotal identities, known minimum sizes, an influence tie and fresh lists at successive faces. |
| [check_fit.py](check_fit.py) | Independent enumeration of the restriction table on a ten-bit increasing rule. Each run reaches 38,058 faces. |
| [check_full.py](check_full.py) | Integrates counts on a structured example of 701,196 inputs with 2,048 layers. No dense truth table is used. |
| [check_cyclic.py](check_cyclic.py) | Exhausts 1,874 words and 8,642 reads, including both four-position blocks in the appendix. |
| [check_capacity.py](check_capacity.py) | Conditional samples, replacement counts, information estimates and 1,595 choices of parameters. The probability comparisons use rational arithmetic. The logarithm checks are numerical. |

Open [the interactive example](../votes/index.html) locally or use the [published version](https://nazeeh111.github.io/research/decision-tree-learning/precision/). It runs entirely from the saved data. `node ../votes/draw.cjs --write` regenerates the static SVG.

The example code implements the increasing membership procedure and the separate unate list procedure. The general Boolean and random-edge predictors of the paper are mathematical algorithms. There is no complete implementation of those predictors here.
