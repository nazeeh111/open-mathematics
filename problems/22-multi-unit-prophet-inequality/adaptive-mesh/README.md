# How one more draw changes a prophet guarantee

**Update, 31 December 2026.** For the current formal reduction use [the new case lookup](../horizon-comparison/audit/cases.py). For the external comparison use the [corrected second calculation](../horizon-comparison/correction.md). The formal results here are independent of that program.

[Paper](mesh.pdf) · [LaTeX](mesh.tex) · [arXiv source archive](arxiv.tar.gz) · [Lean statement](anc/Check.lean) · [Verification and contributions](review.md)

You see $n$ offers one by one and can keep at most $k$. Each offer is drawn independently from the same known distribution. Values are nonnegative and the mean is finite and positive. A prophet sees all the offers before picking the best $k$. Divide your best expected total by the prophet's expected total. The infimum of this ratio over all such distributions is $v_{k,n}$.

One more draw gives both players more opportunities. Can it improve the worst guarantee? The [general proof](../uniform-lower-bound/) gives a strict drop for every $1\le k\le n$. This paper gives a new proof in Lean for every $n\ge k\ge1500$. For a small example of the question, take just two slots.

## A four-draw policy

For four draws the following rule earns **more than 90%** of the prophet's expectation for every such law. Use the rank of the current offer in its distribution, measured from the top. For example, a cutoff of $1/2$ means to accept in the upper half. Break ties uniformly at random, so an offer with positive mass is spread uniformly across its rank interval.

| Slots left | Can pass twice | Can pass once |
| --- | ---: | ---: |
| 2 | $1/2$ | $5/8$ |
| 1 | $3/20$ | $5/16$ |

After accepting, move down one row. After passing, move one column to the right. Stop when the slots are full. If you have passed twice, take every remaining offer.

Here is how to check a rule against infinitely many distributions. Pick any dollar level and let $x$ be the chance an offer exceeds it. At a cutoff $s$, the chance of both accepting and exceeding the level is $\min(s,x)$. The prophet takes the smaller of two and the number of offers above that level. Its expected count is

$$
B(x)=4x-4x^3+2x^4.
$$

The rule's expected count $H(x)$ is linear between the four cutoffs. For example, the chance of reaching the lower right cell is
$(1/2)(1-3/20)+(1-1/2)(5/8)=59/80$.
Both paths must be counted. [Section 2](mesh.pdf) gives the full expression for $H$ and ten fractions that check the inequality. Each tangent to $B$ lies above its graph. On each interval it therefore suffices to compare $H$ with 90% of one tangent at the two endpoints. The ratio $H/B$ extends continuously to zero and its minimum is strictly above 90%. Adding up the counts over all dollar levels gives the same guarantee for expected totals.

## A five-draw law

Now draw five times from the following distribution.

| Value | 0 | 5 | 7 | 35 |
| --- | ---: | ---: | ---: | ---: |
| Chance | $8/20$ | $7/20$ | $4/20$ | $1/20$ |

Work backwards, always choosing the better of accepting and passing. Even this optimum earns only $1\,347\,689/80\,000$ in expectation. The prophet earns $29\,984\,143/1\,600\,000$. Thus

$$
v_{2,5}\le\frac{3\,850\,540}{4\,283\,449}<\frac9{10}<v_{2,4}.
$$

The four-draw side needs a rule for **every** law. The five-draw side needs just **one** law. If you keep the uniform law on $\{0,1,2\}$ fixed, the ratio actually rises from $117/125$ to $16/17$. [Check the arithmetic](anc/example.py) · [Exact output](verified/example.txt)

[The supplementary Lean proof](four-five/) gives a numerical margin with the same policy and law. It proves $v_{2,4}\ge0.901$, so the drop is greater than 0.206 percentage points. The two values in the comparison are bounds on the infima.

## How the proof works for large capacities

1. Start with a longer policy that guarantees $v_{k,n+1}$ across laws. When it fills $k$ slots it passes $M=n+1-k$ times. The shorter policy has room for one fewer pass.
2. Track the conditional probability that a pass still needs to be removed. At any given history both continuations must use the same incoming probability. If the longer policy reaches a point where it has to accept everything and a deletion is still due, shortening can cost an offer.
3. Bound this cost by a count built from independent yes-or-no trials. The exact recursion can produce a count without that independence property. Interpolating between carefully chosen states gives an upper bound that does have it. This lets us use a variance estimate.
4. The loss in the longer guarantee more than pays for the deletion. The margin applies to every shorter law. Only then do we take the infimum over those laws.

For $n\ge k\ge1500$ the [formal proof](anc/Lag/Original.lean) gives

$$
v_{k,n}-v_{k,n+1}>
\frac{1}{10\,000n}\sqrt{\frac{k}{(n+1)(n+1-k)}}.
$$

The [all-capacity proof](../uniform-lower-bound/) gives a stronger coefficient of $1/400$. It uses two external computations. The new proof removes 1,422,253 pairs from the earlier formal reduction, leaving [11,321,285 pairs](verified/intervals.txt). Section 9 explains why sharpening the variance estimate alone cannot finish the formal verification.

## Find the proof for a particular pair

From this directory in the repository, enter the number of slots $k$ and the **shorter** horizon $T$. For example, with five slots and 22 draws, run

```sh
python3 -I -B audit/cases.py 5 22
```

This compares 22 draws with 23. The longer policy can pass $M=23-5=18$ times. The program points to row 55 of [the rectangles](../uniform-lower-bound/anc/rectangles.txt) and checks the final inequality in [the first calculation](../uniform-lower-bound/verified/rows.txt) and [the second](../uniform-lower-bound/verified/second-rows.txt). With two slots and four draws, the same command with `2 4` points to [the Lean theorem](../uniform-lower-bound/anc/Check.lean).

Omit both numbers to check [all remaining pairs](verified/cases.txt). The [lookup](audit/cases.py) uses the saved cost bounds. To recompute the bounds themselves, follow the [full replay instructions](../uniform-lower-bound/#reproduction).

## Reproduce the results

For the elementary checks, run these commands in this directory with Python 3.10 or later and assertions enabled.

```sh
python3 -I -B anc/example.py
python3 -I -B anc/intervals.py
python3 -I -B audit/nearby.py
python3 -I -B audit/controls.py
```

For the paper and formal proofs, extract [the archive](arxiv.tar.gz) into an empty directory. In that directory run the following with pdfLaTeX, Python, Lean 4.19.0, Lake and the pinned Mathlib dependencies.

```sh
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error mesh.tex
done
sh anc/verify.sh
```

The [125 dependency reports](verified/lean.txt) and [negative controls](verified/controls.txt) record the results of the Lean checks. The archive includes the imported project sources. To recreate it from the repository, run `python3 -I -B audit/package.py /tmp/mesh.tar.gz` in this directory.
