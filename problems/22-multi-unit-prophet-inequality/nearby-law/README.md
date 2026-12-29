# Ten consecutive horizons for one law

[Illustrated paper](nearby.pdf) · [LaTeX](nearby.tex) · [arXiv source package](arxiv.tar.gz) · [Proof checks and contributions](review.md)

You see offers one at a time. You know their common distribution and the number of draws. You may keep two. A prophet sees all the draws before choosing. Your score is the most you can earn **in expectation**, divided by what the prophet earns in expectation.

With $n$ draws, call the worst possible score over distributions $v_n$. Now keep that number as the benchmark and try to find **one distribution** that pushes your score below it with $n+1$ draws, with $n+2$ draws, and so on. You can change your decisions for each horizon. The distribution must stay the same.

**For all sufficiently large $n$, the longest run starting at $n+1$ is ten.** One finite distribution works from $n+1$ through $n+10$. Its score is lowest at $n+6$. No distribution, even one with unbounded rewards, can attain a score at or below the benchmark at both $n+1$ and $n+11$.

![Two rows show how the score changes with additional draws. Building the law at n gives five consecutive scores below the benchmark, with a minimum at three. Building it at n plus three gives ten, with a minimum at six.](horizons.svg)

The [original question](../) allows a different distribution at every horizon. Its infima keep decreasing past the eleventh extra draw. The ten-draw limit concerns reusing a single distribution.

## Try it with twelve tickets

Put these tickets in a bag. Draw one at random, look at its value, then replace it. You decide whether to keep the value before seeing the next draw.

| Ticket value | 0 | 3 | 4 | 16 |
| --- | ---: | ---: | ---: | ---: |
| Number in the bag | 5 | 4 | 2 | 1 |

The guarantee with **four draws** is between 90.688% and 90.689%. The table shows what happens with this bag.

| Draws | Best score on the bag | Compared with the four-draw guarantee |
| ---: | ---: | --- |
| 4 | 91.629% | Above |
| 5 | 90.074% | Below |
| 6 | 89.672% | Below |
| **7** | **89.615%** | **Lowest** |
| 8 | 89.898% | Below |
| 9 | 90.358% | Below |
| 10 | 90.892% | Above |

The percentages are rounded. The score on this bag is below the four-draw benchmark **only at 5 through 9 draws**. The [integer calculation](verified/bag.txt) checks through forty draws. At forty, a player can already earn more than 90.7% of 32. At later horizons the player can ignore extra draws and the prophet can never earn more than 32. The [Lean proof](anc/Tickets.lean) covers every horizon, including the separate bounds on $v_4$.

This small example illustrates how to check one distribution. The large-$n$ theorem does not specify a starting horizon.

## Why ten?

**Start three draws later.** A worst-case distribution can be described in the limit by a bounded reward and a credit for rare, very large offers. Start with that description for $n+3$ draws. Put the credit into a small fraction of the highest rewards. This gives an ordinary mean-one distribution with at most $2n+4$ distinct values. The proof bounds the error introduced by the change.

**Look at the third extra draw.** A distribution that is nearly worst possible at one horizon has a predictable upward bend in its score nearby. An exact bound on this bend shows that a distribution reaching the benchmark at both the first and eleventh extra draws would have to score **less than the worst possible score** at the third. That contradiction gives the upper bound. [Figure 5 and Section 7](nearby.pdf#page=20) show the calculation.

**Allow a long wait.** The argument also excludes reaching the benchmark at the first extra draw and again anywhere from $n+11$ to $An$, for any fixed $A>1$ once $n$ is large enough. At much later horizons the score can return. Section 8 constructs a law whose scores come arbitrarily close to the limiting worst case and to 100% infinitely often.

## Check the claims

Run from this directory with Python 3.10 or later.

```sh
python3 -I -B anc/tickets.py
python3 -I -B anc/verify.py
python3 -I -B audit/alternative.py
python3 -I -B audit/chart.py --check
```

The first command is a quick check. The next two cover the integral estimates. The final command checks the diagram. See the [verification guide](review.md) for the formal scope, the independent checks and the source package.
