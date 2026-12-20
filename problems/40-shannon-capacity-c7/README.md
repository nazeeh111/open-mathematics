# Shannon capacity of the seven-cycle

**Investigation paused on 20 December 2026.** The [new paper](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/matching/main.pdf) proves
```math
3.258852129545237 < \Theta(C_7) \le \frac{7\cos(\pi/7)}{1+\cos(\pi/7)}.
```

[LaTeX, data and checks](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/matching/arxiv.tar.gz) · [Research revision](https://github.com/nazeeh111/open-mathematics/tree/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/) · [Status and obstacles](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/PAUSED.md) · [Lean coverage](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/lean/Matching.md#four-phases) · [Contributions](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/matching/NOTICE.md)

Theorem 15.1 keeps the earlier menus and coordinates the two sides of each copy with a choice among four phases. The [verification](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/matching/README.md#four-phases) includes a traversal of 39,837,111 alternatives and a [separate reconstruction](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/audit/four_phases.py) of all 800 retained masses and 70,400 demands. The exact capacity is open. The interval up to Lovász’s bound has width below $0.058815077848858392733208298072381372$.

Nazeeh Abdul-Hadi’s construction builds on Mira’s marked codes and Rethna Pulikkoonattu’s product refinement. OpenAI Codex assisted with the mathematics, search, verification and writing. The linked preprint received a separate internal Codex review. Its local geometry and counting hypotheses have a written proof. External peer review and an end-to-end Lean proof of the new threshold remain open.

## Earlier 700-coordinate certificate

The files in this directory preserve the earlier construction. The links above point to the later research revision. There is an explicit independent set, a code of size [M](data/verified.json) in 700 coordinates with

```math
3.258840828519472217045278549235
< M^{1/700} < 3.258840828519472217045278549236.
```

The decimal interval here bounds this particular code. Its two exact counts at dimension 700 are compared below. The earlier construction builds on the collaborative work credited in this directory. The original Lean development here leaves numerical hypotheses to be checked separately.

[Lower-bound paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Tables](paper/numbers.tex) · [Source archive with the certificate](paper/arxiv.tar.gz)

[Attribution and file terms](NOTICE.md) · [Exact replay history](data/replays.json) · [Construction data](data/code.json.gz) · [Search](search/) · [Lean 4](lean/)

The [first code](data/first.json) had count $M_0$ in the same dimension, and $M^{700}>M_0^{700}$. Each of the thirteen external replays is compared at its own dimension by [integer exponentiation](check.py).

## What can be obtained by rounding the 382-point orbit

The [appendix](paper/rounding.tex) gives a sharp bound for balanced rounding with arbitrary phases followed by deletion. The maximum is 362, or $362^k$ on products of $k$ independently chosen rounded images. For the particular translation of [Polak and Schrijver](https://arxiv.org/abs/1808.07438) it is 357. Their extension to 367 uses ten new words. This calculation restricts a way of producing codes. It gives no upper bound on unrestricted five-coordinate codes.

[A separate enumeration (by the author)](audit/orbit.cpp) uses the raw orbit and checks all 21,293,813,776 choices after normalizing one phase. It constructs full matchings in the 2,851,248 cases left by its local tests. A [separate calculation](audit/fixed.py) checks the witness and the fixed translation.

## A limitation of projection bounds

[Paper](trace-bound/main.pdf) · [LaTeX](trace-bound/main.tex) · [Source archive](trace-bound/arxiv.tar.gz)

For every real $p>0$ and every integer $d\ge1$, the Schatten projection bound satisfies
$\mathcal O_p(C_7^{\boxtimes d})=(7/2)^d$. This also covers the extension to $0<p<1$ for classical capacity. Consequently even grouping letters and changing the exponent cannot beat Lovász's bound on this graph. The [projection formulation](https://arxiv.org/abs/2612.15316) is due to Yinan Li, who credits Erald Cala with an independent trace-norm bound. The proof in the paper is uniform in matrix dimension. It gives $n/2$ for every cycle of length $n\ge6$ and every $p>0$.

## Translation-invariant inertia bounds

[Paper](inertia/main.pdf) · [LaTeX](inertia/main.tex) · [Source archive](inertia/arxiv.tar.gz) · [Two exact checks](inertia/)

For Hermitian weighted adjacency matrices whose entries depend only on the difference vector, let $I_d$ be the optimum inertia bound on $\alpha(C_7^{\boxtimes d})$. Then $I_d^{1/d}\to 5$. No permutation symmetry is assumed. The proof uses Ramsey's theorem and a finite set of exact integration rules. The two checkers verify these rules in different bases and cover all 5,040 orderings. This is a limitation of the method. With arbitrary weights an elementary clique cover already gives a limsup at most $7/2$.

## Tensor powers on constant-composition codes

[Paper](tensor/main.pdf) · [LaTeX](tensor/main.tex) · [Source archive](tensor/arxiv.tar.gz)

Consider tensors whose powers restrict to nonsingular diagonals on every code in which all words have the same symbol counts. The paper gives a finite test for this property. It proves that geometric rank is at least the Haemers minrank over the algebraic closure. The result extends [Mergen's clique-fitting bound](https://www.gokhanmergen.com/agentic-information-theory/papers/haemers-quantum-functional-barrier.html) to this larger class. On the seven-cycle the optimal exponential rate is $7/2$ when one optimizes on each strong power or its largest composition class separately. For powers of a single admissible matrix on largest classes the optimum is $7/2^{6/7}$. Both values concern limits of the method.

## Translated autocorrelations

[Paper](autocorrelation/main.pdf) · [LaTeX](autocorrelation/main.tex) · [Source archive](autocorrelation/arxiv.tar.gz) · [Finite checks](autocorrelation/examples.py)

For a code $C$ let $D_C(z)=|C\cap(C+z)|/|C|$. Consider real kernels with $K(0)=1$ and $K*D_C\le 1$ for every code. The best estimate obtained by summing over translations has exponential rate $\vartheta(C_m)$ for every odd $m\ge5$, even when the kernel changes at every dimension. Requiring a fixed kernel to work under all tensor powers has a unique optimizer. In contrast, the best symmetric one-coordinate kernel fails already in the square. Run `python3 -IB autocorrelation/examples.py` for the examples.

For the seven-cycle the optimized real-valued bound at each finite power is strictly below $\vartheta(C_7)^n$. The exponential rate remains unchanged. The pointwise indicator version in [Stage 31, Option 3](https://github.com/Casey-allard/shannon/blob/505a9eada6deda52e936bcb56417f42c973ef955/research/stage31_nonconic_linear_pfr/STAGE31_EXACT_CAPACITY_REPORT.md#L187-L190) fails on the two-word code $\{-1,1\}$. The subgroup case has $D_C=\mathbf1_C$.

## Rank rigidity in the third and fourth powers

*No Lean formalization exists. The exact fourth minrank remains open.*

[Paper](rigidity/main.pdf) · [LaTeX](rigidity/main.tex) · [Source archive](rigidity/arxiv.tar.gz) · [Cover checker](rigidity/cover.py)

Every rank-49 fitting matrix in dimension three determines an affine cover by binary cubes. Compatibility of its two-dimensional sections forces a new lower bound on minrank in dimension four. Over every field the fourth minrank lies between 175 and 189. Run `python3 -IB rigidity/cover.py` to check the upper endpoint. The exact fourth minrank in [Mergen’s second question](https://www.gokhanmergen.com/agentic-information-theory/papers/haemers-quantum-functional-barrier.pdf#page=15) remains open. This result limits a method of proof and leaves the Lovász ceiling unchanged.

## Verify without search

Run these commands in this directory using Python 3.11 or later. The certificate and its inputs are included.

```sh
python3 -B verify.py
python3 -B check.py
python3 -B bounds.py
python3 -B residual.py
python3 -B encode.py 0 1
mkdir -p .work
cc -O3 -std=c11 audit/allpairs.c -o .work/allpairs
python3 -IB audit/cubes.py .work/allpairs
c++ -O3 -std=c++20 rounding.cpp -o .work/rounding
.work/rounding
c++ -O3 -std=c++20 audit/orbit.cpp -o .work/orbit
.work/orbit
python3 -IB audit/fixed.py
```

[The first checker](verify.py) proves separation by cyclic bit shifts and intersects row masks. [The second](audit/cubes.py) uses the fact that two words are confusable precisely when their translates of the binary cube intersect. It scans every pair of rows in C and computes the counts by a different parity formula. The [random-access encoder](encode.py) accepts any integer from zero through $M-1$. The samples in [the controls](check.py) exercise the encoder. The exhaustive arguments below establish separation for the entire code.

## Formal statements

The [Lean 4 entry point](lean/Acceptance.lean) fixes the population, two older counts and the lower endpoint separately from the proof generators. [The upper bound](lean/Upper.lean) also has a standalone build. It gives an all-dimensions comparison with every rational on the upper side of the Lovász cubic between 3 and 7, including a rational enclosure to 36 decimal places. This recovers the classical ceiling. See [the build instructions and scope](lean/).

A full Lean build has checked the [smaller intermediate certificate](data/checkpoint.json.gz) at $3.258840779684074841572139967079$ with all eleven axiom audits passing. It also beats cycle 23 by integer comparison. The larger witness at the top of this page has two numerical verification paths. Its Lean build is separate.

## How to read the certificate

Points in a factor are little-endian integers in base seven with five digits. Two symbols separate when their difference modulo seven lies in $\{2,3,4,5\}$. A row lists factors whose Cartesian product is taken in the given order. Within a product, different words differ in some independent factor. Between products, the checker exhibits a slot in which every pair of points separates. This rules out overlap and justifies addition of the product sizes.

The seven seed families are derived in `seed()`. In an ordinary binary product, label N describes an even number of seed letters A or D, with all remaining letters N. The union of A and D describes odd parity. This follows at each step from the five even and four odd terms in S2a. Reversing the two ports preserves these two classes.

**Coordinates matter.** In side books of widths three through nine each stored point $(a,b,c,d,e)$ emits $(a,2-c,e,b,2-d)$ modulo seven. This is an isometry, so the checker may test separation before the map. It must count parity after the map. Width two instead uses $(2-b,d,a,2-c,e)$ on each seed point before applying Inan's exchanges. The resulting 134,753 pairs are emitted directly.

For each emitted point record which of N and the union of A and D its closed neighborhood meets. Across a row combine possible parities by XOR. An outside word has no possible even parity. Thus it is separated from every ordinary N of the same width. Each book splits into an outside part of size $Q$ and its complement of size $J-Q$. They separate because the book is independent.

The [layout](data/rectangles.json.gz) selects the products, with [rules](data/rules.json) for ordinary operations. For a heterogeneous node with auxiliary source $x$, right operand $r$ and horizontal and vertical books $h,v$, replace the three ordinary rows of families by

```math
\begin{aligned}
N&=x_N r_N\sqcup h_{\rm out}r_D\sqcup v_{\rm out}r_A,\\
A&=x_A r_N\sqcup h_{\rm in}r_D,\\
D&=x_D r_N\sqcup v_{\rm in}r_A .
\end{aligned}
```

Juxtaposition denotes an ordered Cartesian product. An own book uses the left operand's A and D as outside and N as inside. The remaining families keep their ordinary expansions. The checkers recursively verify every required separation in each union through the children, with base cases at the seed sets, the two parts of the same book, and an outside part against a pure even family. No general correctness assumption about an optimizer is needed.

The original seven variable books have 101, 120, 1,014, 8,031, 18,672, 19,875 and 22,405 rows. The two alternatives have 89 and 126 rows. There are 7,721 distinct factors, 84,446,138 within-factor point pairs and 655,573,178 side-row pairs. All 22,001 terminal products use widths $(40,80,55,40,80,55,175,40,80,55)$. The check covers 242,011,000 terminal pairs. The population of the disjoint union is $M$. Its existence implies the displayed capacity lower bound by the definition of the supremum.

### Substitutions at individual occurrences

An occurrence can keep its original inside or outside part. The first kind of replacement uses the even and odd portions of $X^k$. Their respective sizes are $(367^k+277^k)/2$ and $(367^k-277^k)/2$. They are disjoint subsets of one independent code. A physical outside part is also separated from the even portion by its defining condition.

The certificate records 43 replacements as paths in the field `switches`. The [list](search/switches.json) uses a token index followed by row and column pairs. Descend through the ordered summands at that token. At the last component use the ordinary even part in place of an inside part or the ordinary odd part in place of an outside part. This changes only that path in that token, in every terminal use of the token. All the other paths through a shared expression keep their separate meanings.

Before these replacements the identical side books give a rate between $3.258840795535938242799773966346$ and that value plus $10^{-30}$. With exactly these 43 changes the rate lies strictly between $3.258840827669264950321601070159$ and the number greater by $10^{-30}$. The controls verify both brackets by integer powers.

The second kind of replacement changes which book supplies a part. The field `variants` lists 100 addresses for an alternative code of length 15 and 12 for an alternative of length 20. All addresses refer to the original expression. The inside or outside designation stays the same. The two cuts lose 2,048 and 2,084,864 words in total size respectively, yet add 46,976 and 39,486,400 outside words. The latter count has greater weight in the selected contexts. Only parts of the same book are assumed to separate by the inside and outside rule. Multiple changes can affect one product, so the final count includes their interactions. Both verifiers check the resulting unions and all terminal pairs from scratch.

## What changed

[The first construction](https://github.com/nazeeh111/open-mathematics/tree/ccecae49628312830d3a8c348a45c8884de38b85/problems/40-shannon-capacity-c7) conditioned changes in one five-letter factor on several others. Here, products from two codes are combined after removing their intersection and splitting the parts that can conflict. A weighted cut selects compatible rows. For instance, mixing the length-15 code with its reversal in five-letter blocks increases $Q_3$ by 824 without changing $J_3$. At lengths 35 through 45 the two sources are refinements of Casey-allard cycles 22 and 23. A final acceptance test uses the exact 700-coordinate size. Each auxiliary book gives a smaller normalized rate, as checked by [integer exponentiation](bounds.py).

Reflecting the five coordinates of a single block by $(a,b,c,d,e)\mapsto(4-a,-b,4-c,-d,4-e)$ modulo seven gives another code. Even when it has fewer outside words, a cut combining it with the original can increase the outside count. For example, the first reflected cut in width three adds 6,396 outside words. The [residual alphabet check](residual.py) partitions the 104 points that avoid the neutral seed into 45 cliques. The 45 points of $A\cup D$ meet these cliques once each. This determines the capacity of that induced subgraph only.

A second cut in one column chooses a subset of the original and reflected points. Occurrences of the same factor can be changed together across many products, with an optional additional conditioning factor. The program computes the total number of words affected and tests conflicts using the unchanged columns. The two [ordered recipes](search/steps.json) for widths six and nine include both forms of this cut.

The [worked exchange](data/example.json.gz) contains the 582 decoded width-six rows of cycle 22 and the five conditioning sets of the paper's example. The file has its own factor numbering. The controls check all other rows against the changed part.

## Replay prior work

The [input digests](sources.json) pin the 20 data files. The [fetcher](fetch.py) needs Git and network access only to populate missing inputs. No downloaded code is executed.

```sh
python3 -B fetch.py .work/donors
python3 -B replay.py .work/donors .work/replayed
python3 -IB audit/cubes.py .work/allpairs .work/replayed/c23.json.gz
```

[The decoder](replay.py) rebuilds LVfa, Sparks's first witness, LaVerdi, Feng, Sparks X002, Ahmed, and Casey-allard cycles 4, 5, 19, 20, 21, 22 and 23. These are independent mathematical replays. Sparks's Dec 7 [original](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/1445683bc145445cfd1bcb7753782479565e2a9e/updates/2026-12-07) and [successor](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/708730d9ba17032513c8e515c315d2201c7fe967/updates/2026-12-07) have identical witness SHA-256 `e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1`. Later evidence concerns formal verification. For each pair of rates the comparisons use integer cross powers. No individual improvement in a side book is counted as a capacity record.

## Build the papers

All six manuscripts use `amsart` and self-contained bibliographies. The command below rebuilds each source archive, extracts it to a new directory and runs pdfLaTeX there three times. The lower-bound archive includes the mathematical data and both verifiers under `anc/`. It stores the tables as plain JSON.

```sh
python3 -IB package.py paper trace-bound inertia tensor rigidity autocorrelation
```
