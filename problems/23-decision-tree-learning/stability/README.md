# Learning decision trees near maximum influence

[Paper](stability.pdf) · [LaTeX](stability.tex) · [Source bundle](stability.tar.gz) · [Learner](code/learner.py) · [Verification and contributions](verification.md)

**Unrefereed manuscript.** [Molei Wang’s Theorem 1.1](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) gives the prior conditional answer to [the original problem](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf). See the [audit](../prior/). This paper concerns algorithms and conditional lower bounds under additional influence promises.

## What changes near the maximum

The influence of a bit is the probability that flipping it changes the label of a uniform input. Write $I$ for the sum of these probabilities and $\mu$ for their minimum. A tree of depth $D$ has $I\le D$. In dimension $N=(D-a+1)2^a-1$ the largest possible $\mu$ is exactly $2^{-a}$.

For $0\le a<D$, $a\le\log_2 D$ and integer $0\le k\le D$, the two algorithms of Theorem 1.2 have running time $2^{O(D+ka)}$ with $2^{O(D)}$ nonadaptive membership queries.

| Goal | Sufficient promise |
| --- | --- |
| Return an exact ordinary tree of depth at most $D$ | $2^{-a}-\mu\le 2^{-D+k}$ or $D-I\le 2^{-D+k}$ |
| At a uniform input, find an exact certificate of at most $D$ pins with probability at least $2/3$ | $D-I\le k$, which also follows from $N\mu\ge D-k$ |

For global learning, if a depth-$d$ restriction has total influence $d-\Delta$, a parity of exactly $d$ bits or its complement has error at most $\Delta/2$. When this error is small the variables with influence greater than one half identify the support. The search can confine several levels to that set. For a local certificate the algorithm starts with the coordinates that change the given label when flipped. Every certificate must contain them.

## When the time is necessary

Take $k=2r$, with $a=a(r)$ diverging, $a\le\log_2 r$, $a(r+1)=O(a(r))$, $3r\le D$ and $D=o(ra)$. The schedules are polynomial-time computable in $r$. Under the randomized grid-clique hypothesis, Theorem 1.4 excludes time $2^{o(ka)}\operatorname{poly}(2^D)$ even allowing adaptive queries and uniform error $2^{-D}$.

For each global promise separately, the learner may return an arbitrarily large explicit tree within its time bound. It can even start with a depth-$D$ reference tree of error $O(2^{-D+r})$. For local output the two promises hold together and the learner may spend $cD$ pins for any fixed $c\ge1$. The lower bounds allow balanced targets with every bit relevant, an exact formula and three exact expansions. The [few-variable result](../few-inputs/) supplies the source instances. Corollary 1.5 gives the rate under Li’s alternative hypothesis. The global hardness does not extend to fixed error by these arguments.

For general $h=N/D\to\infty$ with $N\le D^2$, Theorem 5.1 puts $N$ times the largest possible minimum influence between $D-\log_2 h-2-o(1)$ and $D-\log_2 h+1$. One part of a variable-length address can serve as parity data on a different branch. This allows a prescribed function to be inserted on a small subcube while keeping every variable influential.
