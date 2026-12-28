# Shortening i.i.d. prophet policies by sorting cutoffs

[Illustrated paper](shorten.pdf) · [LaTeX](shorten.tex) · [arXiv source package](shorten-arxiv.tar.gz) · [Verification and contributions](review.md)

You have a rule for choosing two of five offers as they arrive. Before you see the first offer, you learn there will be only four. How much can you gain by adapting the rule you already have?

The best guarantee rises from **89.1850%** of the prophet’s expected reward to **90.6881%**. The prophet sees all the offers before choosing. The guarantee is the smallest ratio of expectations the rule can approach as the common distribution varies. A gain of **1.5031 percentage points** is available if you can design a new rule from scratch.

![The original split recovers 49.76% of this gap. Sorting at one slot and one pass recovers 50.24%. Sorting throughout recovers 52.40%.](share.svg)

These percentages measure the **share of that gain**. For example, sorting throughout gives a reward guarantee of **89.9726%**. It recovers just over half the gap and still falls short of 90%. The [unrestricted four-offer problem](../adaptive-mesh/#a-four-draw-policy) allows a better policy.

**One more option.** With a 1% chance of switching to the top fifth, the rule with mean cutoffs guarantees **90.0369%**. The [follow-up paper and interactive example](../static-option/) explain why a slightly narrower cutoff can miss the target.

## How can a rule skip an offer that never arrives?

A five-offer rule that fills both slots takes twice and passes three times. A four-offer rule has room for two passes. It can keep the five-offer rule’s record by sometimes writing down a pass **before requesting an offer**. This is the simulated pass, or skip.

At each step the rule knows whether it has used the skip. Looking only at the record of takes and passes hides that fact. From a given record the same chance of still owing a skip must be used when planning both possible decisions. Figure 2 shows why a take followed by a pass can give a different chance from a pass followed by a take.

On a real offer, a cutoff of 0.2 means “accept the top fifth of the distribution.” Ties are broken at random. A **split** allocates cutoffs between histories where the skip is pending and histories where it has already been used. The original rule allocates them using an auxiliary random number. The new rule sorts the cutoffs and assigns the largest to the pending case.

* **One change.** At a suitable decision with one slot and one pass left, sorting improves the expected reward of the randomized rule for every eligible distribution. This works for any calibrated tree with at least two passes. Figures 2 and 3 explain the construction.
* **A caution.** Replacing the randomized cutoffs by their averages in each case can change the sign of that improvement for a particular distribution. Figure 4 gives a two-valued example. A guarantee across distributions and a comparison on one distribution answer different questions.
* **The best split in this example.** With the five-offer tree in Figure 5 fixed, sorting at every step is optimal among the allocations in Section 2.4. The proof allows these allocations to depend on the known law. It makes no claim that sorting is optimal on every other tree.

For the original question, see [the general proof](../monotonicity/monotonicity.pdf), [the quantitative bound](../uniform-lower-bound/reach.pdf) and [the proof for two choices in Lean](../two-choice-kernel/). The two horizons have separate infima. The [law test](anc/brackets.py) also gives an example in which the ratio for a single law goes **up** from four to five offers.

## Reproduce the results

Use Python 3.10 or later with its standard library. From the directory containing this file, run

```sh
python3 -I -B anc/verify.py
python3 -I -B audit/tables.py
python3 -I -B audit/chart.py --check
python3 -I -B audit/row.py
python3 -I -B audit/package.py --check
```

The first command also works from the extracted archive. The others check the repository’s recorded outputs, figure, worked example from the general theorem and archive. The [instructions](anc/README.txt) explain the separate Lean check. The [eight local results](anc/Support.lean) concern the sorting inequality, the continuation costs and the change of sign for averaged cutoffs.

For a clean build extract the source package into an empty directory. In that directory run

```sh
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode shorten.tex
done
```

The source uses the standard `amsart` class. It includes the five vector figures, all tables and the bibliography. The article is an unrefereed preprint.
