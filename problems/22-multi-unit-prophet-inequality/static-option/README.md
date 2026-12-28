# Adding a static threshold to an i.i.d. prophet policy

[Illustrated paper](option.pdf) · [LaTeX](option.tex) · [arXiv source package](arxiv.tar.gz) · [Verification and contributions](review.md)

You can keep two of four offers. You know their common distribution, but each decision is final. A prophet who sees all four takes the best two. Can a small change to your rule guarantee **90% of the prophet’s expected total** for every distribution?

Start with the [shortened five-offer rule](../optimal-splitting/), using the average cutoff at each decision. It guarantees **89.9726%**. Before seeing any offers, toss a coin that comes up heads **one time in a hundred**.

* On tails, use your usual rule.
* On heads, accept the first two offers in the **top fifth** of the distribution. If fewer qualify, just keep those. Break ties uniformly at random.

The new guarantee is **90.0369%**, rounded. Narrowing the top fifth to the top 17% can push the result just below 90%.

![Two implementations begin at 89.9726%. With a static threshold the best guarantee for random cutoffs is 89.9925%. For mean cutoffs it is 90.0408%. Switching to the top fifth 1% of the time gives 90.0369%.](choices.svg)

## Try the two cutoffs

[Open the interactive example](explore.html) locally. On GitHub, select **Download raw file** and open the saved HTML file in a browser. The two sliders change the cutoff and the chance of switching. Everything runs offline.

Select **Try 17%**. Suppose each offer pays one with probability 21.64% and zero otherwise. Even some of the ones must be passed over to stay within the top 17%. The fixed rule alone earns only 79.81% of the prophet’s expected reward on this law. Even at a 1% chance of switching, that pulls the mixture down to **89.99923%**.

Select **Try 20%**. The fixed rule alone now earns 92.98% on the same law. The mixture earns **90.13087%** on it. The worst case comes from a different sequence of laws, as paying offers become arbitrarily rare. The sliders use the printed probabilities in Table 1 as exact inputs and show numerical estimates. The [rational checks](verified/four.txt) and the [Lean proof for the tables](anc/Table.lean) establish the two sides of 90%.

## Why does a coin toss suffice?

You could study the law and choose between the original rule and **any** fixed threshold. Theorem 2.2 shows that a single coin and a single rank cutoff, chosen independently of the law, achieve the same worst-case guarantee. Knowing the distribution is still necessary to tell whether an offer is in its top fifth.

The proof breaks rewards into layers. At height $y$, an offer contributes one unit to the layer if its value exceeds $y$. Adding up the layers by integration recovers the reward. For a fixed mixture, it suffices to compare the expected number of successful selections with the prophet’s count at each height. The hard part is finding a single distribution that simultaneously limits the original rule **and every cutoff**. The tangent in Figure 2 gives the weights for building that distribution.

At most four possible offer values suffice to approach the worst case. In the example with mean cutoffs all four are necessary. Even allowing arbitrary distributions, the infimum in that example is approached but never attained. Figure 4 shows the two positive layers that, together with a vanishingly rare large offer, make the bound sharp.

## What this says about adjacent horizons

The unrestricted four-offer guarantee is higher, about **90.6881%**. With five offers it is **89.1850%**. [Separate certificates for both infima](../optimal-splitting/anc/brackets.py) establish that comparison.

Section 3 shows how an extra threshold improves a lower bound whenever shortening leaves a positive payment proportional to the mean. Section 4 explains how to keep the same coefficient when two outcomes share a decision. The [worked calculation](verified/paths.txt) exhibits equal and opposite errors there. The [general horizon proof](../uniform-lower-bound/) supplies the cost estimates over all capacities.

## Check the example

From this directory, with Python 3.10 or later, run

```sh
python3 -I -B anc/verify.py
python3 -I -B anc/verify.py --sources
python3 -I -B audit/controls.py
python3 -I -B audit/chart.py --check
python3 -I -B audit/package.py --check
```

For the interactive example, with Node.js also available, run `python3 -I -B audit/curve.py`. The [build instructions](anc/README.txt) cover pdfLaTeX, the arithmetic from the extracted archive and the two Lean files. The paper is an unrefereed preprint.
