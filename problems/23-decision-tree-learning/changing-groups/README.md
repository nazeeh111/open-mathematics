# Learning monotone decision trees with changing groups

[Paper](groups.pdf) · [LaTeX](groups.tex) · [Source bundle](groups.tar.gz) · [Try the lights](https://nazeeh111.github.io/research/decision-tree-learning/#changing-groups) · [Proofs and checks](verification.md)

**Nine lights, two switches.** With both switches off, every light must be on. With the first switch on, each row needs a light. With the second, each column needs a light. With both on, one light anywhere suffices. The learner can set all eleven bits and see one answer. It starts without the wiring or even the names of the switches.

On this board the learner used 377 distinct queries to identify the switches and all four rules. The same description then produced four ordinary trees. All misses were positive inputs. The final tree matches the minimum exact size, computed separately on this example.

| Requested uniform error | Leaves | Depth | Misses in 2,048 inputs |
| ---: | ---: | ---: | ---: |
| $1/4$ | 76 | 9 | 142 |
| $1/8$ | 85 | 11 | 64 |
| $1/64$ | 88 | 11 | 8 |
| $1/4096$ | 100 | 11 | 0 |

## The theorem

Let the target be increasing and computable by some tree with at most $s$ leaves. Suppose $k$ hidden control bits select disjoint groups among the remaining inputs. Each group has to say yes. Within one group every yes can be certified by at most $r$ high bits. The groups, their sizes and every test can change when the controls change. A variable may appear in many certificates for its group.

[Theorem 1.2](groups.pdf#page=2) finds such a representation or proves that none exists for the supplied bounds. Its deterministic total time for this step is

$$
 (8r^2)^k(2+n+s)^{O(r)} .
$$

On success it also writes a tree with uniform error at most $\varepsilon$ in at most that time bound times $\varepsilon^{-4}$. The tree has depth at most $k+6r\log_2 s+4\lceil\log_2(1/\varepsilon)\rceil$. For fixed $r$ and $k=O(\log(2ns/\varepsilon))$ this is polynomial in all the parameters of the [COLT 2022 question](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). The output may be larger than the original tree. It has no false positives. Its own monotonicity is not required.

## Why small witnesses suffice

Take one minimal yes input. Turn off a few of its high bits. A **repair** is a minimal set of previously low bits that restores the yes. If the same new bit is needed in two repairs, those repairs can reveal which positions must share a group. Further tests check that repairs made in separate groups work together.

If no partition works, the algorithm exhibits a smaller cube with no valid partition. Every possible control set must include at least one of its free bits. This turns the witness into a small list of first tests.

[Theorem 1.3](groups.pdf#page=3) bounds the number of free bits needed by $4r^2$. The [rectangular construction](groups.pdf#page=10) requires $\lfloor(r+2)^2/4\rfloor$ for every $r\ge2$. At width six the example uses a four by four board. Its rule fails the width requirement, yet fixing any one light makes a valid representation possible.

## What remains open

Even a [decision list](groups.pdf#page=15) with $2m+1$ leaves can require $m-r$ control bits when $m>r$. Such lists are easy to evaluate directly. The example shows why the extra promise cannot simply be deduced from the leaf count. The general increasing-target problem remains open in this investigation.

[Run the learner](code/groups.py) · [Check the numerical claims and formal scope](verification.md)
