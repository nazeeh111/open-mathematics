# Learning decision trees from pivotal edges and variable comparisons

[Paper](orders.pdf) · [LaTeX](orders.tex) · [One-file source bundle](orders.tar.gz) · [Verification and contributions](verification.md) · [Problem record](../README.md)

These are partial results for [the monotone-target milestone in Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). The learner always outputs an ordinary decision tree. No result here gives a polynomial bound on every increasing target.

## What the algorithms use

An exact comparison $i\succeq j$ means that exchanging inputs $01$ for $10$ on $i,j$ never decreases the output. Let $w$ be the minimum number of chains covering the variables and $H$ the number of minimal true inputs plus maximal false inputs. Every realizing tree has at least $H$ leaves. For the sampling results, $s$ is a supplied upper bound on the size of a realizing tree.

| Information about the target | Access | Output and cost |
| --- | --- | --- |
| Increasing with $w$ comparison chains | [Membership queries](code/compare.py) | Exact tree with at most $H^w$ leaves in $\operatorname{poly}(n,H)H^w$ time. Chains, width, certificates and size are all hidden. |
| Increasing with $w$ approximately ordered lists | [Uniform examples](code/pivotal.py) | At most $s$ leaves in $\operatorname{poly}(n)(s/\epsilon)^{O(w/\delta)}$ time. A fraction $\delta$ of pivotal edges for each later variable must cease to be pivotal on toggling each earlier one. |
| Important paths recovered with at most $k$ distinguishing pins | [Uniform examples for unate targets or membership queries in general](code/pivotal.py) | At most $s$ leaves in $(n+1)^{O(k+1)}\operatorname{poly}(s,1/\epsilon)$ time. Later occurrences can expose earlier tests. |
| Increasing with a good shared order | [Membership queries](code/ending.py) | Exact tree minimizing the largest number $P$ of leaves at one level among orders without skips. Time polynomial in $n,1+P$. The program also certifies the lower bound. |
| Interchangeable groups of sizes $m_i$ | [Membership queries](code/grouped.py) | At most $s$ leaves in $\operatorname{poly}(n,s,1/\epsilon)\prod_i(m_i+1)^2$ time. The groups are hidden. |

The approximation guarantees have uniform error at most $\epsilon$ with probability at least $2/3$. They require the stated sample sizes. The hypothesis need not retain the extra structural promises. The [term-specific swap bound](code/defects.py) is another sufficient condition for efficient exact learning in a common order.

## Credit and limits

[Molei Wang, Appendix H](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) already proves polynomial-time strongly proper learning from uniform examples for bounded occurrences, including arbitrary targets. His work includes pruning at small pivotal mass and recovery from descendants. Section 3 compares the masking condition with his recurrence count. The width-one identification case has earlier [oracle algorithms](https://doi.org/10.1137/S0097539793269089).

Asking all short filters can be superpolynomial even on an OR of disjoint conjunctions. Grouping interchangeable variables handles that example. A monotone address function, in turn, can have many incomparable variables and need a very large tree if required to query every preceding variable in one order. See Sections 3 and 6–8 for the precise restrictions.

## Reproduce

Run the following in this directory with Python 3.10 or newer. The paper also needs pdfLaTeX and the packages listed in the build script.

```sh
set -eu
python3 -B package_preprint.py
for name in audit orders observations swaps
do
    python3 -BO "code/$name.py" | cmp - "code/$name.json"
done
```

The [verification guide](verification.md) distinguishes population calculations, finite runs, sample guarantees, and the scope of the [Lean statements](../barrier/lean/CompareAcceptance.lean).
