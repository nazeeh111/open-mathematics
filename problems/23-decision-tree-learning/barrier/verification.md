# Verification of the uniform-query barrier

The [paper](uniform-learning.tex) proves an implication about algorithms, followed by a conditional lower bound. The two conjectures are explicit in Section 1. They are inputs to the conditional conclusion. The checks below do not assert either conjecture as a theorem.

## Checking the original requirement

| Requirement | Where it is used |
| --- | --- |
| Realizable Boolean target | A satisfying labeling supplies an exact cover. Lemma 3.3 constructs an exact ordinary tree and counts every copy of a continuation. The learner needs no guarantee on a low-value instance. |
| Uniform distribution | Lemma 4.1 counts each consistent leaf by the number of distinct raw coordinates it fixes. A repeated query has no extra probability cost. |
| Adaptive membership queries | Definition 3.2 specifies a fixed Boolean answer even when several terms succeed. Every query is evaluated using the very same sampled public instance. |
| Weakly proper output | Choose the exponent bounding the learner before setting the soundness of the game. The argument reads an explicit tree of arbitrary polynomial size. Theorem 5.5 also covers bounded numbers of parity tests per node and labeled affine partitions. An unrestricted branching program or polynomial as output falls outside the proof. |
| Confidence and running time | Lemma 2.1 bounds sampling failure, including the bias of a fixed number of fair bits. Two learner calls on one sample, accepting a verified zero certificate from either, give overall acceptance at least $7/9$ in the satisfiable case and at most $1/8$ in the low-value case. Calls are time-capped even off promise. The independent validation proof uses different constants. |
| Padding | Restrict only the extra XOR bit to zero. An unused coordinate need not have negligible conditional error at a chosen value. Delete its literal from the verified zero certificate after applying the uniform leaf argument. |

## Exact computations

[The transcript](code/certificates.json) is regenerated in memory and compared to the saved integers by the [replay program](code/replay.py). The option `--emit` prints a new candidate transcript without replacing the saved one. Additional [unit tests](code/test_reduction.py) check the interfaces and negative controls.

* All two- and three-label binary predicates are tested with separate and coincident endpoint groups. There are 294,912 three-label relation and row-subset pairs. A weighted enumeration compares clone optima to original optima on small multigraphs with parallel edges and an isolated vertex.
* For two draws from a three-edge instance with two clones per endpoint, all 4,096 twelve-bit seeds give 144 ordered samples. Eighty of the samples have 28 preimages and 64 have 29. The test also forces the bounded rejection sampler to abort.
* For the eight- and sixteen-bit row tables, the replay checks every color on every face fixing at most one and two positions, respectively. This covers 34 and 2,052 face–color pairs. A defective coloring is rejected.
* A two-variable equality instance has four rows and nine terms. With the variables in separate groups, four colors per row and two events per list, the 141-bit oracle has a tree with 2,931,204 leaves counting multiplicities. The 39,380 consistent paths partition $2^{141}$ points. Every zero path excludes every event and every one path fixes a successful event. A second run uses both variables in one group and one shared singleton list per event. Its 1,099 reachable paths partition $2^{65}$ points.
* A separate enumeration checks all 14,400 triples of a nonempty event incidence pattern on four slots, a nonempty retained subset and an orientation of every pair. In the 1,952 feasible covered triples, including 1,056 with retained overlap, every elimination order preserves coverage. A 13-bit instance with the two lists $\{0,1\}$ and $\{0,2\}$ plus two empty lists checks all 8,192 labels against an independent decoder and the unfolded tree. Both orientations of the comparison permit event zero to succeed.
* A 36-bit example uses length-two lists. Every one of the 2,593 partial assignments of width at most two has a checked positive extension of additional width at most five. Some comparison bits affect four events, attaining the auxiliary incidence bound.
* The separate ten-bit example checks the fully unfolded tree against all 1,024 labels and checks the balancing bit and one unused bit on 4,096 points. Additional tests drive a small adaptive query routine, a failed first invocation, a malformed output, and an output sensitive to dummy coordinates.
* In the second protocol the test oracle has 16,384 input bits. The first learner call fails. The second call reconstructs a tree from membership answers, then passes 1,024 fresh uniform examples. The negative controls include a constant answer that disagrees on a chosen sample and a shared subtree whose two occurrences count twice.
* On a 51-bit example the replay constructs and directly checks a forcing extension of width at most nine for all 5,203 consistent partial assignments fixing at most two coordinates. This is a finite test of the extension mechanism. It is not a gap instance at the asymptotic reduction parameters.
* The three-bit recurrence checks 1,616 combinations of eligible target, depth and leaf budget against the counting inequality. The greedy comparison uses exact arithmetic at $h=2^{18}$ for both phase bounds and the strict local quarter comparisons. It checks the concentration exponent $16384/75$ and the logarithmic split cap $57{,}529{,}073{,}664$ for the pooled sampler. This is an arithmetic check of the proof, with no simulation of an enormous tree.

### Explicit inputs, affine outputs and the address embedding

The representations are constructed without a cover. Only the test that builds the realizing tree receives one.

* The [DNF and binary polynomial tests](code/test_formulas.py) check all 8,192 raw points of a two-row example with 24 double successes. The disjunction has mass $536/8192$. The complementary branch uses a three-bit index into prefix lengths on 15 data bits. The two branches together give exactly $2^{31}$ positives on the 32-bit cube. The [mixture construction](code/formulas.py) also passes all 648 eligible triples of numerator, denominator exponent through nine and index width. A separate check verifies the private guard pivot on all 2,593 shallow cells of the 36-bit example.
* In the [spectrum tests](code/test_spectrum.py) six events on 11 bits have 808 disjunction positives, 640 parity positives and 800 Kushilevitz positives. The two layers of comparisons give trees of 244 leaves and depth 13 before suppressing repeated tests. The [symbolic expansions](code/spectrum.py) including the balancing bit have 27 binary coefficients of degree at most four for parity, and 335 real and 501 Walsh coefficients of degree at most nine for the six-input gate. The tests evaluate the binary polynomial on every point. Independent Möbius and Walsh transforms of the full 4,096-entry truth table check every coefficient in the other two representations.
* The [affine code](code/affine.py) uses binary polynomial arithmetic. Its [tests](code/test_affine.py) compute the 196,864 Walsh coefficients of every nonconstant output character for strengths one and two. Their common absolute value at each strength gives a positive lower bound by inversion on every required affine cell. The tests also invert the map back to a cell using the saved support bits. In a negative control, changing the free guard bits without protection triggers a second event and cancels the parity.
* One test constructs a 101,888-bit oracle with 1,024 events and 256 rows. It uses $b=2$, $A=64$, $k=1$, $D=128$, $B=64$, $h=2$, $\ell=1$ and $\Delta=4$. Every 64 rows miss at least 768 events, and both pin inequalities hold with equality. Initially 63 equations put 32 pivots in one guard block and 31 in the next. Protecting the first header makes the second block eligible. The test checks the final rank 64, isolates a single success, and recovers the initial point. These are parameters for the local lemma, independent of the SAT construction.
* The [address tests](code/test_address_frontier.py) check 23,714 ordered full binary tree shapes up to 11 leaves and 32,906 revealed sets for the projection lemma through eight terminal positions. On the six-bit address function the minimum numbers of errors among disjoint XORs of widths one, two and three are 24, 16 and 16 out of 64. The middle optimum can use two disjoint two-bit ANDs. A full 16-bit cube checks the [lift](code/address_frontier.py) and its relevance and leaf counts. A 16,384-bit fixture exercises all four calls, including failed, inaccurate and malformed answers.

The [small-excess learner](code/threshold.py) implements Proposition 6.2. It takes the membership oracle, dimension, leaf budget, accuracy and a fair-bit source. It omits zero empirical scores without changing the retained sum and uses exact uniform counts when cheaper than sampling. [The checks](code/test_threshold.py) compare the dynamic program on all 256 three-bit truth tables and all eight budgets to a separate enumeration of functions by budget. The profile check searches for a minimum-mean comparator for each of 65,534 nonconstant four-bit functions. It verifies 327,670 level estimates. Of these functions 12,870 are balanced, 7,588 have optimum strictly below their own threshold and 6,080 attain it. The first count can overlap with the other two. The guard tests range over all nontrivial dyadic label probabilities with denominator through 16. The learner does not cover unrestricted targets.

The small examples use compact parity-based row tables to keep the fixtures tractable. The earlier 10-, 51- and 65-bit fixtures share a single slot for each singleton list. The 13-, 36- and 141-bit checks include the full slot space and overlapping or non-singleton lists. The greedy reservation table from Lemma 3.1 is checked independently. The implementation's large-instance routine rejects parameters outside its sufficient margins. The theoretical reduction handles the finite initial segment by exhaustive decision.

## Lean proof boundary

[Acceptance.lean](lean/Acceptance.lean) specifies the finite implications with the value tests and learner promise expanded. The model uses finite sets and exact counts. An ordinary tree can test a bit twice. Its leaf count includes both copies of every repeated subtree.

| Files | Checked statement |
| --- | --- |
| [Cube](lean/Barrier/Cube.lean) | Under the local positive-certificate condition, a sufficiently accurate small tree for a mostly zero target exposes a reachable zero leaf of bounded width. The complementary density condition rules out such a leaf. |
| [Extract](lean/Barrier/Extract.lean) | One representative per leaf covers all reachable paths. Recomputing the path prevents inconsistent transcripts from certifying zero. The executable search checks feasible row colors, forced exceptions and auxiliary conflicts. It succeeds exactly when the tree exposes a zero certificate of the required width on the raw oracle. |
| [Proof](lean/Barrier/Proof.lean), [Lists](lean/Barrier/Lists.lean), [Layout](lean/Barrier/Layout.lean) | A color table exists for each strength. Clustering, the simultaneous list comparisons and guards give a Boolean function. A cover yields a tree with the stated bound. In the other case each small pin set has a forcing extension. The formal layout allocates every ordered slot pair, even unused pairs. |
| [Source](lean/Barrier/Source.lean), [Reduction](lean/Barrier/Reduction.lean), [Padding](lean/Barrier/Padding.lean) | The binary constraints give the necessary incidence bounds, completeness and rounding guarantee. Reindexing and padding give a balanced function on exactly $n$ bits. In the two cases there is an exact tree with at most $n$ leaves or every tree with at most $n^r$ leaves has error strictly above $256/n$. |
| [Moment](lean/Barrier/Moment.lean), [Clones](lean/Barrier/Clones.lean), [Sampling](lean/Barrier/Sampling.lean) | A fixed grouping and a single map on sampled games work before the exceptional set is used. The exceptional set has mass at most $1/12$ for an ideal sample with replacement, by integer moment bounds and a union bound over all clone labelings. |
| [Validation](lean/Barrier/Validation.lean), [Decision](lean/Barrier/Decision.lean), [Coins](lean/Barrier/Coins.lean) | Two independent calls on that one sample use $n/16$ fresh uniform validation points each. The error in either direction is at most $1/4$ with ideal draws. For any enumeration and a power-of-two seed space at least 24 times the size of the ideal sampler space, reducing an index modulo that size gives error at most $1/3$. |
| [Bounds](lean/Barrier/Bounds.lean), [Large](lean/Barrier/Large.lean) | For every leaf exponent $r$ and fixed $q\ge2$, common constants work for all sufficiently large $N$. Before the game or learner is chosen, there is a power-of-two dimension $n$ with $\lfloor\log_2 n\rfloor\lfloor\log_2 N\rfloor\le400qbN$. The finite validation conclusion follows with no extra numerical margins as assumptions. |
| [Public](lean/Barrier/Public.lean), [Uniform](lean/Barrier/Uniform.lean) | The direct Boolean evaluator checks the row words, comparisons and private guards. The proof covers every legal choice of table, lists, clusters and coordinate numbering. For every admissible grouping there is an encoder satisfying the public rules, and every such encoder gives the required decision guarantee. The theorem also proves that a suitable grouping exists. |

The final statement is [Game.uniform_reduction](lean/Barrier/Uniform.lean). The quantifiers fix the output exponent before the alphabet. The original soundness threshold is $1/(32T^2)$ with $T=128\cdot32(r+1)$. The implementation specification [Game.Uses](lean/Barrier/Uniform.lean) contains no condition on the optimum or satisfiability of the instance. The choices are made on a sampled game subject only to the publicly checkable load bound. The learner’s random string length and indexing of the sampler space are arbitrary. The learner cannot inspect the fresh validation points. On samples over the incidence cap the formal validation procedure may vote on an arbitrary substitute oracle. Immediate rejection also works since the proof charges the entire exceptional event.

The hypothetical learner takes a total function and a finite coin string. This includes each adaptive query program after fixing its coins and imposing its clock on every input. The correctness premise only concerns balanced targets with a realizing tree of at most $n$ leaves. The output cap concerns all inputs, with a fixed one-leaf replacement for malformed, oversized or late answers. No learner is postulated to exist. The proof allows choice for finite enumerations. The paper specifies how to construct them efficiently. Lean does not extract the Python implementation or prove bounds on Turing machine running time. The search proof concerns the raw system. The two-call simulation uses validation. The quantitative extensions, stronger output models, explicit input formulas, fixed-bias threshold, XOR bounds and greedy analysis are paper proofs.

Lean uses the standard logical principles of propositional extensionality, classical choice and quotient soundness. The [kernel replay](lean/Replay.lean) loads external dependencies into a clean environment and imports local declarations as data. It rejects a safe project axiom or a missing target, then asks the Lean kernel to recheck the safe definitions and theorems without compiler-only unsafe or partial declarations. The replay checked 607 safe declarations from 19 project modules and excluded 729 unsafe or partial compiler declarations. A negative control changed the expected lower bound from $256/n$ to $512/n$ with unchanged numerical assumptions. The independent type check rejected the altered statement. The two conjectures and the greedy counterexamples are outside the formal proof.

The separate [executable checks](lean/Smoke.lean) evaluated all 512 points of a one-row system with two different exception allowances. They exercised six path or feasibility checks, including an unreachable zero leaf and the width cap. In a second system, two slots contain $\{0,1\}$ and $\{1,2\}$. Private guards isolate each event in turn. The tests vary the orientation of the shared comparison and whether an opposing slot is proposed. All twelve cases match the rule that the winner matters only on the symmetric difference. These are finite runs of the Lean definitions. The general comparison guarantee is in [Layout](lean/Barrier/Layout.lean).

### Uniform parameters checked in Lean

For simpler integer estimates the formal family uses more conservative constants than the main paper. With $A=32(r+1)$, $T=128A$ and $J=32T^2$, it sets

$$
b=32+512AqJ^2 4^q,\qquad t=32AbqJ^2,\qquad m=4tN.
$$

The formal tail parameters are $t$ and $u=32AbqJN$. Write $G=2^{4q}$, $h=\lfloor\log_G N\rfloor$, $P=2^{qh}$. Then $q^h\le P$ and $P^4\le N\le G P^4$. The formal grouping has $k=\lfloor3N/h\rfloor+1$ available groups. Use $B=P^2$, $\ell=h$, at most $4GP^3$ clusters, $W=5P^3$, $D=Akb$ and $n=2^{10bk+4}$. The cutoff is $N\ge G^H$ with

$$
H=32+32qG+2^b+8b+8t4^q+64Ab4^q .
$$

The proof verifies all inequalities in the same parameter record, including the input space for unused ordered slot pairs. These deliberately large integers give existence bounds. No computation needs to materialize that threshold to check the Lean proof. The finite checks below independently exercise the parameter choices from the paper.

## Compressed scale check

As a direct integer check, the unit tests materialize the number $N=2^{8{,}388{,}608}$ for $q=2$, $c=1$, $C=2^{66}$. All nine size and tail checks pass. At $N=2^{4{,}194{,}304}$ exactly the exception budget fails. The incidence and value tail bounds are checked against $1/24$ each using the integer moment inequality of Lemma 2.1. The point of this check is to exercise the code on the two sides of a threshold. The alphabet is too small for the nontrivial shift example below. No graph or table of these sizes is allocated.

[The scale program](code/scale_witness.py) checks integer inequalities at five symbolic scales. Even the smallest is far too large to allocate. These are nonvacuity checks of the inequalities in the paper, not SAT benchmarks or proof of computational hardness.

Take $A=32(c+1)$, $T=128A$, $\delta^{-1}=32T^2$, $Q=\lceil\log_2(1/\delta)\rceil$, and $q=2^Q$. Round $16Q/\delta^2$ up to a common multiple $C$ of $2q$ and $4/\delta$. Use the fixed $b=2(8+2q+\lceil\log_2 A\rceil)$ of the paper. Put

$$
r=8q,\quad h=2^r,\quad P=q^h,\quad N=P^4,\quad
B=P^2,\quad k=3N/h,\quad U=4^q C.
$$

The program compares exponents to check $U\le h$, $2^b\le h$, $2^b\ge64Ab4^{q+1}$, $16b\le h$, $48Ab\le h$ and $48A4^q b\le h$. With $m=CN$, $M\le UN$, $\Delta\le4Uh$ and $D=Akb$, these imply both pin inequalities and the list capacity bound. In detail, $\ell=\lfloor Ch/(24Ab)\rfloor$ lies between $Ch/(48Ab)$ and $h^2$, and $4D\Delta/m\le48A4^q b$.

The base case and induction ratio for $2^h\ge h^5$ at $h\ge32$, together with $2^{(Q-1)h}\ge16Q$, give $P\ge16Qh^5$. Thus $3+\log_2 M\le B$ and $W_0=(8b+B)2P+B\le5P^3$. The raw dimension is at most $8bkP+BM+kP2^bB/2\le6P^7$. These bounds put the raw input length and inverse accuracy below $2^{kb}$, since $kb\ge 3P^4/h$. There are at most $4P^3$ clusters and $\log_2(1+W_0 F)\le4Qh^2$ by the support and exception bounds. The log of the verification cost is at most $16Qh^4P^3\le P^4/h\le kb$. An intentionally undersized scale fails the exception-budget check.

Both sides can occur at these scales. On a perfect matching put every cyclic shift predicate once per pair. Its optimum is $1/q\le\delta$. Each vertex has two clones. A possible sample repeats every shift on every clone pair $C/(2q)$ times. This has $CN$ constraints, incidence $C$ per clone and unchanged value by independent rounding. Replacing all shifts by identities gives a satisfiable counterpart. These examples make no assertion about how hard either particular graph is.

## Independent review

A fresh review compared the guard argument to the pinned ICML proceedings PDF, including the individual score estimates. Two fresh reviewers examined the initial learning reduction. A blocking finding invalidated the first candidate premise. Fixed-width SAT now has subexponential algorithms, and one-hot variables give the same qualitative upper bound for exact fixed-alphabet CSPs. The reduction's stronger quantitative time bound survives. The revised proof uses the literal-occurrence rate and linear-vertex conjectures specified in [the literature record](literature.md). Neither ordinary ETH nor a claim of hardness for all subexponential running times is used.

A separate reading of the complete manuscript checked balanced inputs, the accuracy parameters and the average-depth transfer. It identified that the positive-completion property concerns the unbalanced oracle on a good sample, and that the sampling time should include the number of vertices. Both qualifications appear in the revised text. The finite checks and internal reviews are distinct from external refereeing.

A quantitative review identified the need to impose the width cutoff even on an otherwise valid all-zero path. A regression case hands the verifier a chain with a genuine zero certificate of excessive width, which is rejected. A further independent audit checked the reduction with overlapping lists. The raw dimension bound counts even empty slots. Clusters are filled to capacity except possibly the last, and the quantitative clock uses linear vertex blowup. The weaker little-o condition on the number of vertices in Section 1 applies to the polynomial-time conclusion.

Fresh reviews of the appendix checked the two phase durations at different tolerances and the sampler’s joint accuracy and size claim. The pool discussion specifies which routing rules it covers. A separate reviewer checked both explicit representations, including the need to count each surviving event only once for parity. The fixed-bias audit prompted an explicit minimum across root budgets and the inheritance of smaller-budget candidates at every state. These reviews checked mathematical arguments rather than certifying priority or either conjecture.

The review of the finite Lean implication distinguished existence of a certificate from finding one. The revised proof includes [the executable search](lean/Barrier/Extract.lean) and checks the public recipe, the output bit and the truth criterion separately in [Acceptance.lean](lean/Acceptance.lean). A review of the address proof checked the orthogonal projections, including products with address bits split between factors. Separate reviews checked the guarded affine completion and the short representations. The revised statement specifies that a full expansion lists every nonzero coefficient and that fixing the balancing bit retains the original dimension in the output budget.

## Reproducible preprint

The [archive](uniform-learning.tar.gz) contains exactly the [standalone source](uniform-learning.tex) with the references included. Two independent extractions, each built with three pdfLaTeX passes using [the packager](package_preprint.py) and TeX Live 2026, produced identical [PDFs](uniform-learning.pdf). All 33 pages were rendered and checked visually. The logs contained no unresolved references, overfull or underfull boxes or missing characters. The PDF check matched all 26 cited items to the bibliography and external links, resolved 143 internal links and verified embedded fonts.

| File | SHA-256 |
| --- | --- |
| `uniform-learning.tex` | `d3c2003bd9e4ad044e531e9ce8d825aa3831ad21986d53cfee7f1f1f5a18f622` |
| `uniform-learning.tar.gz` | `45c78f93bd2f7fe9f5d518381683d42beeb3f1a10470682b96d8e37360f5568d` |
| `uniform-learning.pdf` | `ce70baca20c4b52f9212c640c2d924d10150fc92dcc26b6bab632f48ffb1ccf1` |

The 41 Python tests, certificate replay, symbolic scale checks, four-bit profile enumeration, Lean project build, expected types, kernel replay and executable checks all passed. See the [commands](README.md#reproduction) to run them.
