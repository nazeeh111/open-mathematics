# Learning decision trees from estimates and partial labels

[Read the paper](pieces.pdf) · [LaTeX](pieces.tex) · [Source archive](pieces.tar.gz) · [What was verified](verification.md) · [Lean proofs](../barrier/lean/CutAcceptance.lean) · [Fixed queries](../barrier/lean/BucketAcceptance.lean)

We see answers from a hidden decision tree. Our task is to write a tree of our own that gives the right answer on almost every input. The target is increasing if switching any bit from 0 to 1 can never change a yes to a no.

For [the monotone question in Section 4 of Blanc, Lange, Qiao and Tan](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4), we know the number of bits $n$, a leaf bound $s$ for the unknown tree and the error tolerance $\epsilon$. We may ask for answers at inputs of our choice. The goal is success probability at least $2/3$ in time polynomial in $n,s,1/\epsilon$, including writing every copy of every subtree. Larger output trees are allowed.

**We can do this in several cases. The general increasing case remains open.** The first two results also work with ordinary uniform examples for increasing targets.

For a short tour, follow the three figures. [Figure 1](pieces.pdf#page=3) shows how to count mistakes inside a tree. [Figure 2](pieces.pdf#page=12) compares two choices of the next test. [Figure 3](pieces.pdf#page=17) shows the one input the certificate lists leave open.

## What rank measures

Before each test, guess which way the input will go. Count the mistakes on the worst path. The smallest possible count is the tree's **rank**. A leaf has rank zero. At a test, take the larger of the two child ranks, adding one on a tie. Guess the branch with higher rank so a wrong guess always lowers the remaining rank. The rank of a function is the least rank of any exact tree computing it.

An OR of a thousand bits has rank one. Predict zero until the first one, which ends the search. A wrong prediction of a branch can still lead to the correct final answer. An $s$-leaf tree has rank at most $\lfloor\log_2 s\rfloor$. That general bound is too large for the first guarantee below.

| Result | Information the learner gets | When the time is polynomial |
| --- | --- | --- |
| [Rank search, Theorem 1.1](pieces.pdf#page=2) | A rank bound and uniform examples for an increasing target, or fixed membership queries for an arbitrary target | At fixed error the first search allows rank up to order $\sqrt{\log_2(2ns)}$. The pruning method described below improves this range. |
| [Groups of tests, Theorem 5.2](pieces.pdf#page=13) | The same two ways of getting data, plus a budget and a separation bound | At most logarithmically many tests in groups on each path can leave a target covered by rank search. Each group must be separated from the rest by an inverse-polynomial gap in influence. The groups and their lengths are hidden. |
| [Hidden formulas, Theorem 1.4](pieces.pdf#page=4) | A size bound and adaptive membership queries to an increasing target | Disjoint pieces satisfy any of the three bounds in [Definition 1.3](pieces.pdf#page=4). Above them, small gates can be nested freely. At gates of bounded DNF or CNF width, the definition limits how often a path uses an unmarked input. |

For a precise common scale put $L=\lceil\log_2(2(n+1)s/\epsilon)\rceil$ and $\ell=\lceil\log_2(16/\epsilon)\rceil$. In the first two rows a terminal rank bound $r\ge1$ suffices when $r^2\log_2(2+\ell/r)=O(L)$. The second row allows $O(L)$ group tests on each path. A rank bound for the whole target is unnecessary in the third row.

[Proposition 5.4](pieces.pdf#page=14) gives a second option. It adapts the pruning method of [Blanc and coauthors](https://arxiv.org/pdf/2109.00637#page=7) to cap the rank of the returned tree. It suffices that $(r+\ell)\log_2(2+r/\epsilon)=O(L)$. At fixed accuracy this reaches $r=O(L/\log_2(2L))$. For very small errors the first search can have the better bound.

## Why changing the order helps

An input's **influence** is the probability that flipping just that input changes the answer on a uniform word. Consider six bits and four ways to get a yes. The answer is yes whenever one of the following sets consists entirely of ones.

* $a,b,d$
* $c,d$
* $a,e$
* $a,b,c,f$

We have two tests to spend. After that, the rule must have rank at most one. This means that at every further test one of the two answers must end the search. The most influential bits are $a$ and $d$. If we first read $a$ and see one, the highest score now belongs to $e$. Seeing $e=0$ leaves three ways to win, namely $bd$, $cd$ and $bcf$. Here $bd$ means that both bits must be one. No single test can end the search on either of its two answers, so this rule cannot be such a list. Committing to read $a,d$ together works.

| Values of $a,d$ | What remains |
| --- | --- |
| 0, 0 | Always no |
| 0, 1 | Read $c$ |
| 1, 0 | Yes if $e$ is one or if $b,c,f$ are all one |
| 1, 1 | Yes if at least one of $b,c,e$ is one |

The [group learner](code/prefix.py) discovers how many positions to take. It tries the most influential position alone, then the first two positions together, and so on within its budget. Earlier failed choices count toward its time. On this example it wrote a [12-leaf tree](code/stages.json) that is correct on every input.

The [pruning alternative](code/pruning.py) used eight leaves. It ignored the fourth way to get a yes. Only the word $111001$, written in $a,b,c,d,e,f$ order, needs that fourth condition. The [exact check](code/verify_figures.json) found error $1/64$, within the requested $1/8$.

[Theorem 4.1](pieces.pdf#page=9) gives an infinite family on which **one bad first trial** makes the rank search examine at least $2^{\Omega(r^2)}$ distinct restrictions. It holds at fixed error, even if all later choices can change, when the learner starts with a most influential position and uses the paper's full thresholds. This counts computation by that search. It gives no general lower bound on learning. [Corollary 5.3](pieces.pdf#page=14) shows that taking two groups handles the whole family in polynomial time, including at variable error.

## A finite check with ordinary examples

The example stream hides an OR of disjoint conjunctions. The learner receives no names of relevant bits. For each run, an independent set of 512 examples decides whether to accept the proposed tree. A separate exact check enumerates the combined support of the target and the returned tree.

| Input bits | Training examples | Leaves | Rank | Errors on fresh examples | Exact uniform error |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 8,192 | 59 | 3 | 0 of 512 | 0 of 512 assignments |
| 96 | 4,096 | 242 | 4 | 6 of 512 | 56 of 4,096 assignments, about 1.37% |

In the second run only 12 bits occur anywhere in the two rules. Each of their $2^{12}$ assignments stands for $2^{84}$ full inputs. This is why the smaller enumeration gives the exact error. These particular seeded runs are examples. The probability guarantee is proved in the paper.

## When it is safe to leave a piece unfinished

A certificate is a set of bits that forces an answer. In an increasing function a minimal certificate of a yes uses only ones, and a minimal certificate of a no uses only zeros. The learner keeps lists of both kinds. Even if the lists do not cover every input, it can sometimes solve a piece using just its known labels. If a proposed answer fails a check, the learner can often use that very input to discover another certificate.

* An OR of three disjoint pairs has eight minimal negative certificates. The [membership learner](code/cut.py) used seven. The [four passes](code/verify_figures.json) left 7, 5, 3 and 1 words uncovered. The learner asked 49 distinct questions and wrote a 19-leaf tree correct on all 64 words.
* The first example in the paper accepts if at least two of the first three bits are one or the last ten are all one. Keeping only the first three bits causes four errors in 8,192. In this test the deterministic sample used the whole cube. The four misses come from dropping the rare condition. There were zero unfinished paths.

## Reproduce the checks

Use Python 3.10 or newer from this directory. The examples use only the standard library and the existing learner modules in this project.

```sh
cd code
python3 -BO examples.py check
python3 -BO certificates.py check
for name in examples certificates statistics_test stages verify_figures \
            audit_groups audit_cutoff audit_queries; do
    python3 -B "$name.py" | cmp - "$name.json" || exit 1
done
```

The two `check` commands read saved trees. The loop reruns training, tests and counts, including failed guesses. Leave assertions enabled for the independent query checks. [Program notes](#call-the-learners) and [verification details](verification.md) explain the different checks.

## Call the learners

Run from `code/`. A word is an integer whose binary digits are the input, starting with bit zero. A leaf is a Boolean. An internal node is a triple of a one-bit mask and the zero and one subtrees. Every occurrence counts separately. Evaluating a returned tree uses no oracle.

```python
from fractions import Fraction
from cut import learn
from by_rank import predict

def answer(x):
    return any(x & pair == pair for pair in (3, 12, 48))

tree, info = learn(6, 15, Fraction(1, 8), answer,
                   arity=3, width_limit=2, initial=9)
print(info["queries"], info["leaves"])
print(sum(answer(x) != predict(tree, x) for x in range(64)))
```

The printed counts are `49 19` and `0`. The leaf bound 15 follows by reading the pairs in order. There are two ways to reach the next pair. Either the first bit is zero or the first bit is one and the second is zero. Starting with three leaves for the last pair and working back gives seven and then fifteen leaves.

* [by_rank.examples](code/by_rank.py) takes `n, rank, epsilon, sample`. Each call to `sample()` supplies a fresh uniform word and its label. Training starts with small trials. A trial is accepted only after fresh validation. Setting `trial_size=0` invokes the full theoretical sample bound.
* [batch.learn](code/batch.py) takes `n, rank, epsilon, oracle` for any Boolean target. Its query list is independent of the answers. For small cubes it uses all words when that is cheaper.
* [prefix.examples and prefix.queries](code/prefix.py) add a group budget and influence margin. Their exact call order is `n, rank, budget, epsilon, margin, sample` or the same with an oracle. Here `rank` applies at the ends of the paths after the groups. The learner caps `budget` and `rank` individually at `n`. Set `prune=True` for Proposition 5.4. Use a group budget of zero to test that pruning method by itself.
* [cut.learn](code/cut.py) uses the hidden formula theorem. The arguments `arity`, `width_limit` and `unmarked` describe the upper gates and the maximum number of unmarked passages. The program defaults to logarithmic arity, width three and one unmarked passage. The optional `initial` changes the first rank search allowance. The learner doubles it on insufficiency.

The proven sample sizes, query lists and upper bounds on gate costs can be extremely large. These are reference algorithms. For the tested scales start with the supplied examples. The [exact selector learner](../gate-rank/selectors.pdf), [comparison paths](../continuations/) and [current open step](../gate-rank/research.md) have different guarantees.
