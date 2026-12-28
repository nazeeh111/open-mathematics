# Replaying the two-choice proof in Lean’s kernel

[Original theorem](../../monotonicity/lean/Prophet58/PairComplete.lean) · [Direct application](PairGoal.lean) · [Recorded run](transcript.txt) · [Paper](../two.pdf)

For two choices, the worst-case ratio **strictly decreases at every step** starting at two offers. The quantitative result checked here is

$$
v_{2,T} - v_{2,T+1} > \frac{1}{500T(T-1)} \qquad (T\ge 2).
$$

For each horizon the selector knows the law. It is nonnegative, has finite positive mean, and is the same at all draws of that experiment. Take the optimal expected online reward and divide it by the expected sum of the two largest draws. Only then take the infimum over laws, separately on the two sides.

## Read the two endpoints

* [`strict_original`](PairGoal.lean) writes both infima out. In each numerator the supremum ranges over rewards of measurable decisions based on the observed prefix. The denominator integrates the largest attainable two-item total on each sample.
* [`separate_seeds`](PairGoal.lean) allows a different independent source of private randomness at each horizon. It proves the same quantitative lower bound. The seed spaces need not be the same.

To see exactly what is being compared, follow the [law](../../monotonicity/lean/Prophet58/Law.lean), [product measure](../../monotonicity/lean/Prophet58/IID.lean), [measurable decisions and budget](../../monotonicity/lean/Prophet58/Adapted.lean), [set of expected rewards](../../monotonicity/lean/Prophet58/Recover.lean), [top-two sum](../../monotonicity/lean/Prophet58/Selections.lean) and [independent seeds](../../monotonicity/lean/Prophet58/Seed.lean).

The file also applies the finite certificate, the limit theorem and the comparison from [the paper](../two.pdf). The replay checks the five named conclusions in the original two-choice module, the finite verification theorem and four named application theorems.

## Run the check

Use the pinned project in a working copy of this repository with Lean 4.19.0 and its Mathlib dependencies. Start in this directory.

```sh
python3 -I -B controls.py
cd ../../monotonicity/lean
python3 -I -B ../../two-choice-kernel/kernel/replay.py --sources
lake build Prophet58.PairComplete
lake env python3 -I -B ../../two-choice-kernel/kernel/replay.py
```

The first command checks the published transcript and six deliberate changes made in memory. [Expected output](controls.txt). The second Python command checks only the source inventory. The full command can take hours. It uses the existing project objects, builds one fresh application object and reads every project module in the import closure. A successful run ends with the kernel and source checks shown in the transcript.

## What the replay checks

1. [The driver](replay.py) walks the imports of the two-choice theorem, checks the direct statements and verifies a combined SHA-256 digest of the 116 project sources, three version and build files, the earlier application and the two Lean files here.
2. [The checker](Replay.lean) imports the external dependencies and rejects a project module in that base. It reads the 116 compiled project objects and one newly compiled application as data. It compares the ordered direct import names with the source inventory, excluding `Init` and ignoring import flags. It uses Lean’s own kernel to replay mathematical declarations in dependency order.
3. The recorded run checked **2,765 distinct declarations and five additional proofs**. A duplicate theorem needs the same statement and parameters. The extra proof body is checked separately under a temporary name while the original theorem remains available. This tests the validity of the proof and allows the original theorem as a dependency. The checker requires each named conclusion to be present in the indicated module and verifies types again after replay.
4. Lean’s dependency collector found only propositional extensionality, quotient soundness and classical choice. It skipped **130,233 compiler entries marked unsafe or partial**, including nine marked as unsafe axioms. The dependency check rejects any such entry used by a checked proof. It also rejects project axioms that are not marked unsafe.

## Limits

This is an additional check with Lean’s own kernel. It trusts Lean, its object reader and the external imports, which comprised 3,628 modules on the recorded run. It is intended for this project’s trusted compiled inputs. It does not execute a separately implemented proof kernel.

The source digest and import comparison do not by themselves prove that an existing object was compiled from particular source bytes. The application was freshly compiled against the existing objects. The [standalone reproduction](../README.md#standalone-reproduction) starts from the archived source files for a separate build. The negative controls exercise the transcript checks only.

This replay concerns the original two-choice theorem. The [stronger coefficient](../../uniform-lower-bound/anc/Check.lean) and the [all-capacity comparison](../../uniform-lower-bound/review.md) have separate verification records.
