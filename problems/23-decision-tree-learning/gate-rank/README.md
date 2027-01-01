# Learning monotone decision trees

**Can we learn a small decision tree quickly if changing an input from 0 to 1 can never lower the answer?** This is the monotone case of [Blanc, Lange, Qiao and Tan, §4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). **It remains open.**

We know how many bits there are ($n$) and an upper bound $s$ on the number of leaves of some correct tree. We can ask for the answer at any input. The goal is to write a single tree that gets at most an $\epsilon$ fraction of all inputs wrong. The algorithm must succeed with probability at least $2/3$ and run in time polynomial in $n,s,1/\epsilon$, including the time to write the tree. The first table below lists deterministic learners. The hidden scan uses a randomized search.

**[Four switches in a sealed box](hidden-scan/)** · [Find the order](https://nazeeh111.github.io/research/decision-tree-learning/hidden-scan/) · [Paper](frequency.pdf) · [Run the learners](code/README.md#learning-an-interrupted-scan) · [Proof scope](verification.md)

A tree that follows either of two rankings, or combines them, can be forced to ask many more questions than necessary. On the same family a randomized learner uses the stopping test of a hidden scan to recover its order. The proof gives a polynomial exact algorithm, even when every switch has been renamed. A separate [search by sampling](frequency.pdf#page=7) pays for the chance of finding any useful group of questions.

**[The ninth question](bounded/)** · [Try both paths](https://nazeeh111.github.io/research/decision-tree-learning/saved-question/) · [32-page paper](bounded.pdf) · [Run the learner](code/README.md#bounded-occurrence-at-every-gate)

The [new theorem](bounded.pdf#page=2) allows arbitrarily long rules at every level of a hidden formula. Each gate needs a fixed bound on occurrences per input in one orientation, or enough interchangeable inputs. For a smaller example, [see which group the tree can skip](paired/) or [compare six choices of starting switch](guards/).

The learner can use a shared answer on a path and still write a tree with no shared nodes. The [formal path theorem](lean/Monotone/GatePath.lean) identifies when an exact comparison must ask every position together.

| Algorithm | What comes out | Where the time goes |
| --- | --- | --- |
| [Bounded occurrence at every gate](code/bounded.py) | Both lists of minimal explanations, then an explicit ordinary tree of uniform error at most $\varepsilon$. | [Polynomial](bounded.pdf#page=2) at fixed occurrence per input, with logarithmically many classes at symmetry gates. No width, chain or depth restriction. |
| [Accounting for failed tests](code/paired.py) | Both lists of minimal explanations and one ordinary tree with uniform error at most $\varepsilon$. | Polynomial under the [per-row condition](paired.pdf#page=3) with logarithmically many classes at symmetry gates. The [weighted search](paired.pdf#page=15) allows wider rows. |
| [Nested bounded-occurrence gates](code/alternatives.py) | Both lists of minimal explanations, then an ordinary tree of uniform error at most $\varepsilon$. | Polynomial for fixed local occurrence and fixed unmarked depth, with logarithmically many interchangeable classes at symmetry gates. [What the grouping needs](guards.pdf#page=2) |
| [One certificate for many signs](../test-lists/code/API.md) | Uniform error at most $\varepsilon$ with at most $(n+1)s$ calls. | Polynomial for a [logarithmic cost of exceptions and constant incidence parameter](../test-lists/lists.pdf#page=13). [How to check it](../test-lists/verification.md) · [Short trees outside this bound](../test-lists/lists.pdf#page=23) |
| [Counting changing edges](code/pair_votes.py) | Uniform error at most $\varepsilon$ with at most $(n+1)s$ membership queries. | Polynomial for fixed depth and degree of hidden polynomial tests with logarithmic extra inputs, or for [bounded occurrences](transcripts.pdf#page=22) with the minimality check. |
| [Moving between minimal inputs](../prime-moves/code/moves.py) | Exact ordinary tree of depth at most $k+w$ | Single exponential in $k+W$ if every live setting uses at most $W$ data bits in union across its linked settings. [Local alternatives](../prime-moves/moves.pdf#page=5) · [Run it](../prime-moves/verification.md) |
| [Comparing small rules](code/markers.py) | Exact tree using at most $(n+1)s$ membership queries. All hidden parameters are optional. | $2^{O(w+k\log(2+a))}\operatorname{poly}(n,s)$ when $k$ controls select a rule on one of several groups of size at most $w$ and distinct groups share at most $a$ bits. [Local version](markers.pdf#page=4) |
| [Recognizing a selected rule](code/addresses.py) | An exact ordinary tree using at most $(n+1)s$ membership queries | Polynomial total time when the [cost of recognizing the rules](pivots.pdf#page=4) is logarithmic in $2(n+1)s$. |
| [A different test after a switch](code/orientations.py) | An exact tree for global controls, or a tree with the requested accuracy for nested controls | Polynomial with logarithmically many global control bits, or a fixed number of control lists per canonical gate, under the [paired restriction condition](orientations.pdf#page=2) for fixed $t$. |
| [Nested matroid gates](code/matroid.py) | An ordinary tree with the requested uniform accuracy | Polynomial time for hidden dependence tests or their Boolean duals at any depth on disjoint inputs. [A variant](code/matroid_local.py) also allows a fixed number of control lists per gate. |
| [Changing groups](../changing-groups/code/groups.py) | Exact disjoint products and an ordinary tree with no false positives | Polynomial time for fixed term width and logarithmically many hidden controls. Every setting can repartition the inputs. [Quadratic witnesses](../changing-groups/groups.pdf#page=3) · [Board](https://nazeeh111.github.io/research/decision-tree-learning/#changing-groups) |
| [Finding a hidden address](../hidden-address/code/repair_learner.py) | An exact ordinary tree of depth at most $k+w$ | $4^k 2^w \operatorname{poly}(n+1)$ time for $k$ hidden controls and at most $w$ data bits per setting, when comparable live rules agree. [Two choices](../hidden-address/address.pdf#page=4) · [Example](https://nazeeh111.github.io/research/decision-tree-learning/repair/) |
| [A hidden variable order](../hidden-order/code/learner.py) | An exact ordered program and an ordinary tree with the requested uniform accuracy | At most $(n+1)s$ membership queries and polynomial time if the target can be read once with a fixed number of states in some order. |
| [General approximation](code/adaptive.py) | A polynomial-size tree with the requested accuracy | The general search takes quasipolynomial time. Several special cases take polynomial time. |
| [Exact groups](code/prime_components.py) | An exact tree with every copy included | At most $(n+1)s$ adaptive queries. Time depends on how well either interaction graph splits into small groups. |
| [Frequent pairs](code/frequent.py) | A tree with the requested uniform accuracy | All queries are fixed in advance. The time guarantee can ignore sufficiently rare interactions. |
| [Exact selectors](code/selector_exact.py) | A tree correct on every input, with at most $ns^2/2$ leaves for a nonconstant target and one leaf for a constant | The number of queries is polynomial. The work between queries can be exponential. A small set of controls at each gate gives polynomial total time. |

### The ninth question

[Interactive example](https://nazeeh111.github.io/research/decision-tree-learning/saved-question/) · [Proof](bounded.pdf) · [Source](bounded.tex) · [Bundle](bounded.tar.gz) · [What Lean checks](lean/README.md#bounded-occurrence-at-every-gate)

[![After eight questions both paths try b and d. Remembering b lets the second one finish a step earlier.](bounded/paths.png)](bounded/)

The planner groups several histories into one remaining question. At the moment of writing the tree, a bit might already be known on only one path. [Figure 6](bounded.pdf#page=17) and the [1,148-switch data](code/evidence/bounded_replay.jsonl) show a case where that difference determines whether the path can finish.

A separate [15-bit experiment](bounded.pdf#page=30) gives 1,116 leaves for exact prediction and 700 at error 1/16. The latter tree misses 1,216 of 32,768 inputs. The [greedy counterexample](bounded.pdf#page=27) gives an infinite family where choosing the longest row and its largest remaining child can cost more than every polynomial in the input bounds.

### Which group can the tree skip?

[Try all 4,096 settings](https://nazeeh111.github.io/research/decision-tree-learning/skipped-votes/) · [Guide](paired/) · [Paper](paired.pdf) · [LaTeX](paired.tex) · [Bundle](paired.tar.gz) · [Verified output](code/evidence/paired_demo.jsonl)

Groups A, B, C and D each vote by majority. Two neighbors must vote yes. Start with B. A no means A cannot help. A yes means A or C suffices, so D cannot help. The tree learns which questions to skip using only membership answers.

The hard part is to account for the questions already asked on a branch. A restored zero can pay for several failed conditions. [Section 4](paired.pdf#page=10) makes that comparison precise. [Section 7](paired.pdf#page=19) counts every copy needed to turn a plan into a tree. The [recursive example](paired.pdf#page=22) also shows why the accuracy scale matters. Leaving out one bit everywhere would exceed the allowed error by at least a factor of four.

### Which switch should you check first?

[Try the six starts](https://nazeeh111.github.io/research/decision-tree-learning/guards/) · [Illustrated paper](guards.pdf) · [LaTeX](guards.tex) · [Source bundle](guards.tar.gz) · [Run the learner](code/README.md#nested-bounded-occurrence-gates) · [Lean scope](lean/README.md#nested-bounded-occurrence-gates)

Two neighboring switches have to be on to light a lamp. In [Figure 3](guards.pdf#page=8), two switches cost one unit each to check. Starting at either costs **209** in the worst case. Starting with a switch that costs 100 brings the total down to **208**. Its answer tells us which of the remaining questions matter.

Now suppose a switch can stand for another decision tree. For example, the lamp can light in three ways.

| What is needed | Which condition belongs only to this row? |
| --- | --- |
| $b$ and $X$ | $b$ |
| $z$, $X$ and $Y$ | $z$ |
| $c$ and $Y$ | $c$ |

The subtrees $X$ and $Y$ appear twice. On one input, each answer can be reused. When writing the tree the learner still counts **every copy** on distinct branches. On a [13-bit example](code/evidence/alternative_choices.jsonl), it found these groups without hints, made 565 queries and wrote 14 leaves. It was wrong on 2,455 of 8,192 inputs, within the chosen tolerance of 15/32.

[Theorem 1.2](guards.pdf#page=3) permits much larger groups. Mark some input positions and group rows that use exactly the same marks. Each group using marks must have one marked position of its own. Within each gate the number of rows using any one position is bounded, after choosing which answer to describe. A path has a bounded number of steps into unmarked positions. Gates with few classes of interchangeable positions have a separate rule. Under these hypotheses the whole calculation is polynomial. [Where the proof stops](guards.pdf#page=38) explains why a small decision tree alone has yet to give the same guarantee.

### When is the next question a waste?

[Try the switches](https://nazeeh111.github.io/research/decision-tree-learning/transcripts/) · [Illustrated paper](transcripts.pdf) · [LaTeX](transcripts.tex) · [Source bundle](transcripts.tar.gz) · [Run the learner](code/README.md#learning-from-changing-edges) · [Lean scope](lean/README.md#learning-from-changing-edges)

A light comes on when any row is full. Once a single zero appears in a row, the rest of that row cannot affect the light. A score that counts old evidence can still favor finishing it. On five rows of two switches, the full-list rule at order one writes **202 leaves**. Checking whether each proof still needs all its switches cuts this to **63**. Both trees are correct on all 1,024 inputs. The [lower bound](transcripts.pdf#page=20) applies only to the stated unfiltered rule with all original records.

[Theorem 1.1](transcripts.pdf#page=2) handles a different situation. The target is determined by a sequence of hidden tests and some extra bits. Each test asks for the sign of a polynomial and can reuse all the inputs. Its own answer can decrease when a bit is turned on. Only the final target must be increasing. The algorithm sees just the usual membership answers. Its time is polynomial when the number and degree of the tests are fixed and the number of extra bits is logarithmic in the input and accuracy parameters.

A [fractional certificate](transcripts.pdf#page=3) gives each bit a nonnegative weight. Changing the answer must cost at least one in total weight. On every subcube there is a word with one system of weights protecting all answers on its path. For a list of $t$ linear tests the [common cost](transcripts.pdf#page=15) is at most $4t^2$, independently of the number of bits. The learner needs neither the weights nor the tests.

### Which switch comes first?

[Flip the six switches](https://nazeeh111.github.io/research/decision-tree-learning/markers/) · [Paper](markers.pdf) · [LaTeX](markers.tex) · [Source bundle](markers.tar.gz) · [Run it](code/README.md#comparing-small-rules) · [Lean scope](lean/README.md#comparing-small-rules)

A light follows $x$ if only $A$ is on, $y$ if only $B$ is on and $z$ if only $C$ is on. No selector means off and two or more mean on. Compare the settings that isolate two data bits. They give opposite instructions for two of the selectors. The learner collects these disagreements, tries a short list of groups and verifies every answer. On the example the top three scores all point to data. In the successful trial the fourth choice, $A$, gives a tree with 13 leaves. It is correct on all 64 inputs.

The groups in [Theorem 1.1](markers.pdf#page=2) can overlap. The same group can switch between AND and OR or carry any other rules consistent with the target being increasing. The local condition also allows a row of windows of length $b$ with up to $b-1$ shared bits between neighbors. The resulting time is polynomial when $k+b$ is logarithmic in $2(n+1)s/\epsilon$.

There are two limitations. The [ordered greedy split](markers.pdf#page=12) can require exponentially many leaves at error $1/512$. Also, an approximation by [nested addresses requiring agreement](markers.pdf#page=14) can cost a linear number of bits even at a fixed positive error. The examples in both results have efficient exact learners. The general question remains open.

### Ten leaves or eleven?

[Try the five-bit puzzle](https://nazeeh111.github.io/research/decision-tree-learning/pivots/) · [Paper](pivots.pdf) · [Source](pivots.tex) · [arXiv bundle](pivots.tar.gz) · [Run the learner](code/README.md#hidden-addresses-and-pivot-orders)

Suppose three switches choose which other two switches can light a lamp. No wire has a label. One way to discover the address is to look for the two-bit rule first. On which settings of the other wires is its whole truth table correct? In the [seven-switch example](pivots.pdf#page=2) the answer gives away the address. The learner found a tree with **26 leaves and zero errors** after 56 distinct queries.

The [cost](pivots.pdf#page=4) pays both for searching for a rule and for every branch created by its tests. For $k$ address bits leaving at most $w$ relevant bits it is at most $w+k\lceil\log_2(2+w)\rceil$. If a large fraction of the remaining address is revealed at every step it is $O(k+w)$. The [overlapping windows](pivots.pdf#page=12) show how this can work when raising an address bit changes one nonconstant rule to another.

A different way to choose a test is to raise all unread bits in one fixed order and find the bit where the answer changes. In the [puzzle](pivots.pdf#page=14) this costs at least eleven leaves for an exact tree, where ten suffice with unrestricted tests. On [larger families](pivots.pdf#page=3) the gap exceeds every quasipolynomial, even for any fixed error below one half. The order can be chosen with full knowledge of the target. The new learner handles both families exactly in polynomial time. This leaves the general question open.

### One board, two questions

Is any row full? Is every column marked? A full row guarantees both. A diagonal passes only the second test. A hidden switch chooses which question counts. The [opening picture](orientations.pdf#page=2) shows the same three marks under each rule.

The [learner](code/README.md#one-board-and-two-questions) gets the answer on inputs of its choice. In this example the ten bits include the switch and nine squares. With six tests it writes **44 leaves**, including 16 places where the tree stops early. It gets 896 of the 1,024 inputs right. At ten tests it gets every input right with 80 leaves. [Figure 4](orientations.pdf#page=22) counts both quantities at every depth.

[Theorem 3.1](orientations.pdf#page=5) describes the smallest ways to fail both a matroid dependence test and a spanning test. On seven or more bits there are just two shapes. One has a center and a rim. The other changes the answers of majority on two complementary inputs. This is a structural theorem for all increasing functions.

The learning guarantee has an extra condition. Different switch settings may use different kinds of tests, provided neither of the two pairs in [Table 1](orientations.pdf#page=3) occurs on the same named data under those settings, for some fixed $t$. The proof uses this condition to make a short list of candidates with a guarantee that at least one works as part of the hidden set. The algorithm never has to know $t$. [Theorem 1.2](orientations.pdf#page=3) gives the exact global result. [Theorem 10.1](orientations.pdf#page=19) handles many levels, and [Section 13](orientations.pdf#page=27) explains why the original question remains open.

### When three edges close a cycle

A path and a triangle each have three edges. Only the triangle closes a loop. Suppose each possible edge gets three sensor readings and is present if two or more say yes. A learner can ask for the final answer on any choice of readings. It sees neither the graph nor the groups of three. [Figure 1](matroid.pdf#page=2) shows the question.

The [new learner](code/README.md#learning-nested-matroid-gates) works even when the status of an edge is determined by another hidden graph, with its own inputs. Each bit must belong to only one child at each level. In general a gate can test dependence in a matroid, or reverse both the input bits and the result of such a test. A graph is one example. Its independent sets are the selections of edges containing no cycle. In any matroid, smaller subsets of independent sets stay independent. Between two independent sets of different sizes, some element of the larger one can be added to the smaller one while preserving independence.

On the four-vertex graph there are 18 sensors. With an allowance of one error in eight, the learner stops after at most 13 tests. It writes **3,692 leaves**, including 1,848 places where it stops with a zero before the full calculation has ended. It misses 28,032 of the 262,144 inputs, about 10.7%. [Figure 4](matroid.pdf#page=22) gives every stopping depth. The exact plan has 11,556 leaves.

[Theorem 1.1](matroid.pdf#page=2) gives a polynomial bound on the whole calculation, including every copy in the output. It puts no limit on the number of levels. [Corollary 6.1](matroid.pdf#page=18) also allows a fixed number of decision lists to control each canonical gate. The lists may change which matroid is tested. All control settings at a given gate must work in one common orientation. [An example with short addresses](matroid.pdf#page=23) explains why this still leaves the general problem open.

### Why two steps ahead can cost more

Put four switches in a row. The answer is 1 when two neighbors are on. Start with a middle switch. If it is off, both switches at the other end must be on. If it is on, either neighbor suffices. Each branch has three possible stopping points, so **six leaves** suffice. Starting at the end needs **eight**. [Figure 1 shows both trees](lookahead.pdf#page=2).

Why choose the end? After two tests it gives more confident predictions on average. Both Gini impurity and entropy prefer it. On 2,144 of the 7,581 increasing five-bit functions, optimizing two tests ahead and choosing again at each node also costs extra leaves for an exact tree, even with the best tie breaking. [Reproduce the comparison](code/README.md#checking-lookahead).

The [large examples](lookahead.pdf#page=4) have depth at most $D$. Let a rule try every plan up to a fixed horizon $h$, take the first test of a best plan and start again. If $h/D$ tends to zero, this can cost more than any polynomial in the promised size $2^D$, even at a fixed error below one half. Yet a [different order of tests](lookahead.pdf#page=8) works, and the selector learner can find an exact tree in polynomial time on these examples. The result limits particular choices of tests. It leaves the general learning question open.

### How much has to be remembered?

The same rule on twelve bits can need sixteen states in one order and only four in another. A [deterministic learner](../hidden-order/) finds an exact program without seeing an order or a wiring diagram. In the [worked example](../hidden-order/order.pdf#page=20) it finds an order using nine states and turns the program into an ordinary tree. Its uniform error is $1/32$ at tolerance $1/16$. [Compare the orders and follow a path](https://nazeeh111.github.io/research/decision-tree-learning/order/).

### When the hidden tests share bits

A switch can rule out two possibilities at once. In [the cube example](../hidden-controls/controls.pdf#page=2), the switches are edges and the possibilities are lit corners. Every switch has exactly the same influence. The [learner](../hidden-controls/) tries to solve one side of a proposed test with less time. It can keep the tree it finds without proving that it found one of the hidden controls. A [second algorithm](../hidden-controls/controls.pdf#page=19) uses membership queries to find short certificates on both yes and no inputs.

There is a limit to reasoning just from the number of fixed bits in an explanation. [A six-bit example](../average-cost/) answers a question of Köhler-Schindler and Steif about average partition cost. A tree has to choose a first question shared by all inputs. A partition has no such constraint. The average costs can differ even when the rule is increasing.

### When to decide on two tests together

Suppose we get to choose two tests before the rest of the rule has to fit a decision list. After seeing one answer, the most influential remaining bit can change. Following that change can make our goal impossible. [Figure 2](../partial-trees/pieces.pdf#page=12) shows an example in which committing to the original pair of tests works.

[Learning from estimates and partial labels](../partial-trees/) gives a polynomial-time learner for separated groups with a low-rank rule left over. Increasing targets need only uniform examples in that theorem. A [second result](../partial-trees/pieces.pdf#page=4) uses membership queries and allows hidden formulas with partially specified pieces. [Code and verification](../partial-trees/verification.md)

### When the bits fall into small groups

Take 12 bits in four groups of three. The answer is one if any group is all ones. The same test on three bits can end in zero in three ways. Each way needs its own copy of the next test. The fourth group appears 27 times. The [exact learner](code/prime_components.py) writes all **121 leaves**, and it gets all 4,096 inputs right. The learner is never told the groups.

To describe the condition, leave two bits free and fix all the others. Sometimes the answer on the two bits is AND. Sometimes it is OR. Make a separate graph for each type of interaction, joining two bits when that type can occur. Look for a small set of bits whose removal leaves small connected groups. The number removed plus the size of the largest remaining group, minimized over choices, is the graph's **vertex integrity**. Either graph can give the guarantee.

* [Theorem 6.1](integrity.pdf#page=9) gives an exact tree if all interactions count. Time is polynomial when one graph has vertex integrity at most a constant times $\log(2ns)$.
* [Theorem 1.1](interleaving.pdf#page=2) allows us to ignore pairs that interact only on a sufficiently small fraction of settings. It gives error at most $\epsilon$ in polynomial time when one resulting graph has vertex integrity at most a constant times $\log(2ns/\epsilon)$. It fixes the queries before seeing any answers. The sample bound is large.
* [A counterexample to the condition](interleaving.pdf#page=12) uses a short address to select any pair of data bits. It has a small tree, yet all data bits are joined in both graphs. **The polynomial-time guarantee for every monotone target remains open.**

There is a separate graph result. [Theorem 1.1 on vertex integrity](integrity.pdf) gives a deterministic algorithm that, for any fixed positive tolerance, approximates the minimum within that relative error in time single-exponential in the minimum, times a polynomial in the input size. This answers the approximation question of [Hanaka, Lampis, Vasilakis and Yoshiwatari](https://drops.dagstuhl.de/storage/00lipics/lipics-vol306-mfcs2024/LIPIcs.MFCS.2024.58/LIPIcs.MFCS.2024.58.pdf#page=12). The exact running-time question is separate.

### When the selector learner is fast

A control is an input that helps select the next part of the rule. Think of 32 switches and one extra bit. If the switches agree, use their value. Otherwise, use the extra bit. The learner discovers that the switches can trade places. It considers just six states when planning this part of the tree. A separate copy of a test is needed at each place where the tree uses it. That gives [126 leaves in the worked example](code/README.md#exact-selectors).

The [paper](selectors.pdf) allows hidden rules nested to any depth. At each gate, including AND and OR, suppose there is a set of control inputs involving $O(\log(2ns))$ original bits such that each setting of the controls leaves at most one other input relevant. This is a condition on the target. The learner discovers the gates and a suitable set of inputs. [Theorem 3.2](selectors.pdf#page=7) also counts certain large groups of interchangeable bits as one control.

### Other polynomial-time cases

The algorithms below have separate entry points and use lists of minimal certificates as they are discovered.

* [Two comparison paths](../continuations/) uses the cost of earlier tests to bound later work, even when a switch changes which inputs matter. The [theorem](../continuations/paths.pdf#page=3) allows one arbitrarily large child per gate or several large children of comparable sizes. [Section 9](../continuations/paths.pdf#page=22) compares it with the earlier guarantees.
* [Charging data requests](../two-data/) sharpens the pair estimate from the section method and permits dense mixed triples at arbitrarily many levels under a square-root condition on child cherry counts. The [comparison with weighted hitting sets](../two-data/simulations.pdf#page=29) separates the sufficient conditions.
* [Weighted hitting sets](code/histories.py) permits a whole read-once control as one position. Any pair of data inputs may survive at a gate, with arbitrary nesting. A [more general theorem](histories.pdf#page=3) permits any bounded section on earlier-level children. The learner finds its own grouping. [Compare 39 and 950 leaves](code/README.md#weighted-hitting-sets).
* [Locating the relevant inputs](code/sections.py) permits the controls at each gate of a hidden disjoint formula to leave **two** further inputs relevant. The pair may vary arbitrarily. With $O(\log(2ns))$ decision lists for the controls per gate, [Theorem 1.1](sections.pdf#page=2) gives polynomial time at arbitrary height. The [general bound](sections.pdf#page=4) includes longer conjunctions or disjunctions and arbitrary triples with a sparsity condition. [Run the ten-bit example](code/README.md#locating-gate-inputs).
* [Searching subsets of gate inputs](code/slot_search.py) allows hidden disjoint formulas with arbitrary nesting. For example, at each gate there may be $O(\log(2ns))$ unknown decision lists whose answers leave at most one further input relevant. The surviving input can vary with those answers and can itself represent a large subtree. [Theorem 1.4](subsets.pdf#page=4) also allows gates controlled by a count of sets with low certificate prices. The [eight-bit example](code/README.md#searching-gate-inputs) compares the two searches.
* [Hidden symmetries](code/count_classes.py) gives an exact tree. For example, an unknown increasing rule may combine majorities on disjoint groups of bits. Each group can have its own size. For $N$ groups of at least $\eta\log(2N)$ bits each with fixed $\eta>0$, the time is polynomial in $n,s$. See the [worked example](code/README.md#learning-hidden-counts) for a rule using several thresholds.
* [Partial lists](code/fractional.py) work in polynomial time when the unknown target is a polynomial threshold function of fixed degree. Neither a formula nor any bound on the coefficients is supplied. The [composition learner](code/partial_gates.py) also works for hidden formulas of fixed height built from such increasing gates on disjoint inputs, even with unbounded arity.
* [Incidence search](code/incidence.py) can learn exactly if the incidence graph of the minimal positive sets is chordal bipartite. The [paper](incidence.pdf) also considers exceptional variables and terms, and shows why two small lists alone need not yield a small exact tree.

For an increasing Boolean function let $L$ be its minimum number of leaves and let $H$ count its minimal ones and maximal zeros together. A leaf can contain at most one of these points. The [first paper](profiles.pdf) measures how many leaves an optimal tree uses beyond this lower bound. If $L=H$, a short certificate at an actual node identifies every favorable test on a particular path through that node. When equality fails, a rank search handles the exceptional leaves without being told their positions. The learner does not need $L$ or $H$.

| Manuscript | Main claims | Files |
| --- | --- | --- |
| [Learning monotone decision trees when two split rules fail](frequency.pdf) | The stopping test reveals the hidden order. [Illustrated guide](hidden-scan/) | [LaTeX](frequency.tex) · [Source bundle](frequency.tar.gz) · [Learners and checks](code/README.md#learning-an-interrupted-scan) |
| [Learning monotone decision trees with bounded occurrence at every gate](bounded.pdf) | Two paths can share the search even if they cannot share the next test. [Illustrated guide](bounded/) | [LaTeX](bounded.tex) · [Source bundle](bounded.tar.gz) · [Learner and checks](code/README.md#bounded-occurrence-at-every-gate) |
| [Learning monotone decision trees by accounting for failed tests](paired.pdf) | Arbitrarily deep hidden formulas under local occurrence and row conditions. [Interactive example](paired/) | [LaTeX](paired.tex) · [Source bundle](paired.tar.gz) · [Learner and checks](code/README.md#accounting-for-failed-tests) |
| [Learning monotone decision trees with nested bounded-occurrence gates](guards.pdf) | A deterministic learner with overlapping groups, a weighted search guarantee and a limit on counting pairs of explanations. | [LaTeX](guards.tex) · [Source bundle](guards.tar.gz) · [Learner and checks](code/README.md#nested-bounded-occurrence-gates) |
| [Fractional certificates for polynomial tests and learning monotone decision trees](transcripts.pdf) | Simultaneous protection, a learner based on changing edges, an exponential obstruction for a greedy score and a repair. | [LaTeX](transcripts.tex) · [Source bundle](transcripts.tar.gz) · [Learner and checks](code/README.md#learning-from-changing-edges) |
| [Learning monotone decision trees by comparing small rules](markers.pdf) | Overlapping groups, the cost of taking the top score and sharp bounds on nested agreement. | [LaTeX](markers.tex) · [Source bundle](markers.tar.gz) · [Learner and checks](code/README.md#comparing-small-rules) |
| [Hidden addresses and fixed pivot orders in monotone decision tree learning](pivots.pdf) | Recognizing a rule through all its answers, overlapping windows and two lower bounds for a fixed pivot order. | [LaTeX](pivots.tex) · [Source bundle](pivots.tar.gz) · [Learner and checks](code/README.md#hidden-addresses-and-pivot-orders) |
| [Switching between matroid tests in monotone decision tree learning](orientations.pdf) | A classification, a learner allowing the switch to change the type of test and a width lower bound at constant error. | [LaTeX](orientations.tex) · [Source bundle](orientations.tar.gz) · [Learners and checks](code/README.md#one-board-and-two-questions) |
| [Learning monotone decision trees with nested matroid gates](matroid.pdf) | Hidden disjoint dependence tests and their Boolean duals, with no height bound. | [LaTeX](matroid.tex) · [Source bundle](matroid.tar.gz) · [Learners and checks](code/README.md#learning-nested-matroid-gates) |
| [The cost of lookahead in monotone decision tree learning](lookahead.pdf) | Optimizing the next several tests can force a large tree on exactly learnable targets. | [LaTeX](lookahead.tex) · [Source bundle](lookahead.tar.gz) · [Experiments](code/verify_lookahead.py) · [Figure checks](code/verify_figures.py) |
| [Learning monotone decision trees from frequent pair interactions](interleaving.pdf) | Small groups after ignoring weak interactions of one sign. The learner controls the cost of expanding approximate block tests. | [LaTeX](interleaving.tex) · [Source bundle](interleaving.tar.gz) · [Learner](code/frequent.py) · [Checks](code/verify_frequent.py) |
| [A single-exponential approximation scheme for vertex integrity](integrity.pdf) | Deterministic graph approximation, randomized deletion with exact budget and relaxed component size, and exact learning from one sign of the certificates. | [LaTeX](integrity.tex) · [Source bundle](integrity.tar.gz) · [Graph search](code/integrity.py) · [Learner](code/prime_components.py) |
| [Exact learning of monotone selectors and the cost of detecting relevance](selectors.pdf) | Every copy is charged using two ordinary comparison trees. With three surviving inputs a relevance test can cost a logarithmic factor in rank. Accurate trees can need to examine almost every candidate block. | [LaTeX](selectors.tex) · [Source bundle](selectors.tar.gz) · [Learner](code/selector_exact.py) · [Checks](code/verify_selector_groups.py) |
| [Weighted hitting sets for learning monotone decision trees](histories.pdf) | Bounded sections on a fixed number of levels. Unlimited nesting through data slots under a purity condition. Exponential cost for two rules that test controls first. | [LaTeX](histories.tex) · [Source bundle](histories.tar.gz) · [Learner](code/histories.py) · [Examples](code/verify_histories.py) |
| [Locating relevant gate inputs in monotone decision tree learning](sections.pdf) | Discover which inputs can interact after fixing controls. The comparisons include arbitrary pairs, a common connective and small functions with a nonzero highest coefficient under restrictions. | [LaTeX](sections.tex) · [Source bundle](sections.tar.gz) · [Learner](code/sections.py) · [Checks](code/verify_sections.py) |
| [Learning monotone decision trees by searching subsets of gate inputs](subsets.pdf) | Two bounds for arbitrary-height disjoint composition, by certificate prices and by a weighted vertex cover. Numeric ordering alone can need superpolynomial time under any relabeling. | [LaTeX](subsets.tex) · [Source bundle](subsets.tar.gz) · [Learner](code/slot_search.py) · [Checks](code/verify_controls.py) |
| [Hidden symmetries and restrictions in monotone decision tree learning](symmetries.pdf) | Exact learning using a sum over groups that can be read together within a leaf budget. Accurate polynomial-size trees can still require more than a bounded number of interaction cliques for approximate description of their residuals. | [LaTeX](symmetries.tex) · [Source bundle](symmetries.tar.gz) · [Learner](code/count_classes.py) · [Gate check](code/verify_cliques.py) |
| [Learning monotone decision trees from partial certificate lists](certificates.pdf) | Deterministic time $s^{O(1+\kappa(f))}\operatorname{poly}(n,1/\epsilon)$ for downward-closed best-case fractional block sensitivity $\kappa$. Also covers hidden compositions of fixed height and fixed gate parameter. Mixing complete-list frequencies and influence can still force superpolynomial output. | [LaTeX](certificates.tex) · [Source bundle](certificates.tar.gz) · [One gate](code/fractional.py) · [Hidden gates](code/partial_gates.py) |
| [Transversals and the size of monotone decision trees](incidence.pdf) | One negative leaf per minimal transversal for chordal bipartite incidence graphs. An exact tree for the padded transversal oracle in a proposed dualization transfer may require $2^{N+o(N)}$ leaves on $N$-variable formulas, even when both lists have size $2^{o(N)}$. | [LaTeX](incidence.tex) · [Source bundle](incidence.tar.gz) · [Learner](code/incidence.py) · [Transfer check](code/verify_selector.py) |
| [Learning monotone decision trees near the extremal-point bound](profiles.pdf) | Time $2^{O(\log^2(2+L-H))}\operatorname{poly}(n,s,1/\epsilon)$. An exact algorithm uses disjoint obstructions on at most four free variables. | [LaTeX](profiles.tex) · [Source bundle](profiles.tar.gz) · [Algorithms](code/rank_lifts.py) |
| [Proper learning of monotone decision trees via read-once formulas](monotone.pdf) | Hidden gates with at most $c$ classes of interchangeable inputs each give $2^{O(c)}\operatorname{poly}(n,s,1/\epsilon)$ time. The rank bound is independent of formula depth. Other results cover conflicting pairs, learning from examples and approximate swaps. | [LaTeX](monotone.tex) · [Source bundle](monotone.tar.gz) · [Algorithms](code/learner.py) |
| [Influences and short certificates in monotone decision tree learning](greedy.pdf) | Mixing two broad split rules can force superpolynomially many leaves at any fixed error below $1/2$. The learner may use arbitrary training and a sublinear per-path budget of exceptions. | [LaTeX](greedy.tex) · [Source bundle](greedy.tar.gz) · [Finite tests](code/verify_greedy.py) |
| [Forgetting tests in monotone decision tree learning](restrictions.pdf) | Polynomial search with a small family of restrictions representing the functions at internal nodes. Exact recovery of the real polynomial in terms of the number of subsets of monomials. A lower bound separates actual paths from representatives. | [LaTeX](restrictions.tex) · [Source bundle](restrictions.tar.gz) · [Exact](code/shadow.py) · [Approximate](code/residual.py) |
| [Choosing restrictions for learning monotone decision trees](faces.pdf) | Oracle answers can guide which coordinates are left free when sampling. On an increasing family, one set chosen this way suffices per node. Every polynomial list of sampling laws fixed in advance needs a growing number. | [LaTeX](faces.tex) · [Source bundle](faces.tar.gz) · [Sampler and learner](code/faces.py) |

## How the search forgets tests

A path in the output records real decisions. For planning, the [fourth paper](restrictions.pdf) allows a different restriction of the original function to stand for what remains to be computed. It may overwrite different bits or use different values. The exact learner compares polynomials after restriction. The approximate learner pays for disagreement on each transition, with a factor of $2^{-d}$ for each occurrence at depth $d$. Every output copy counts, even when several nodes use the same plan.

For example, a [ten-bit increasing function](code/verify_interaction.py) has a smallest tree with 22 leaves. Call two coordinates adjacent if fixing the others can make their AND or OR. Requiring that all tests so far form a clique forces at least $1/32$ error. Allowing a clique to describe only the remaining function recovers 22 leaves with zero error. The separation grows under composition at every fixed accuracy below one half.

In the [sampling paper](faces.pdf), a second example shows a limitation of collecting these sets on the full cube. One can choose a distribution on faces first, use membership queries on them, then check the final tree under **uniform** inputs. For an explicit family, a polynomial-size catalogue fixed independently of the target needs order $\log\log s/\log\log\log s$ sets at inverse-polynomial scores. One product law chosen from the answers suffices with one set. This concerns specified ways to build the table. The randomized [trial](code/faces.py) is separate from the deterministic controller below.

The [new obstruction](symmetries.pdf) allows all cliques and arbitrary reassignment of their bits. It applies at a vanishing error tolerance, even with polynomial growth in the leaf budget. In one sequence, the number of groups is much larger than $\log s$. The [exact learner](code/count_classes.py) handles these same examples using the counts in the groups. This separates two ways of describing a subproblem.

## Run the learner

Use Python 3.10 or later from [code](code/). Inputs are integers in $[0,2^n)$. Bit $i$ has mask $2^i$. A leaf is a bit. An internal node stores a single mask and its two children. The oracle below uses five unknown minterms on six bits.

```python
from fractions import Fraction
from adaptive import learn
from trees import predict, summary

def ask(x):
    return int(any(x & p == p for p in (28, 42, 50, 52, 57)))

report = {}
tree = learn(6, 12, Fraction(1, 8), ask, stats=report)
print(summary(tree), report)
print(sum(predict(tree, x) != ask(x) for x in range(64)))
```

The comparison tree and all structural parameters are hidden. The size bound $s\ge1$ is a promise, and $0<\epsilon<1$. The oracle must answer consistently and coordinatewise monotonically. The algorithm is deterministic, so the probability requirement holds with certainty in this model. Its output need not be increasing. Large polynomial factors, especially the small-bias sets and the fully expanded cutoffs, can make direct runs expensive.

## Why the combined entry point works

The individual algorithms have sound trials. Their sufficient parameters control when a trial must succeed. A success on an earlier trial still meets the requested accuracy. At integer cost $t$, [adaptive.py](code/adaptive.py) tries the following.

* For class limit $\ell$ and restart budget $j$ with $\ell-1+j=t$, it uses the [pair](code/combined.py) and [four-bit](code/separated.py) trials. With $j=0$ the second includes the ordinary gate learner. To bound the output size in every case this entry point limits $j$ to $b=\lceil\log_2 s\rceil$.
* At square costs $t=k^2$ it tries the [certificate learner](code/rank_lifts.py) with exception budget $\min(s,2^k-1)$.
* Starting at $t=1$, it tries [exact polynomial recovery](code/shadow.py), stopping each attempt at $2^t$ subsets. Let $M$ count all subsets of the nonzero monomial supports. Once $h=\lceil\log_2 M\rceil$ is reached, at each multiple of $h$ it allows representatives on unions of $t/h$ such subsets. A nonconstant target has $h\ge1$.
* For $k\ge1$, $j\ge0$ with $t=k(1+b+j)$ it tries [approximate representatives](code/residual.py) on unions of up to $k$ sets with large Fourier weight, using threshold $2^{-j}$. The code also offers a separate randomized trial using joint query probabilities.

Let $\mu_\ell$ and $\nu_\ell$ denote the two packing numbers after excluding pairs in a common admissible module, as in Theorem 5.6 of the gate paper and the substitution theorem of the extremal-point paper. Put $p_\ell=\min(\mu_\ell,\nu_\ell)$. For $n\ge1$ a successful trial occurs by

$$
T_0=\min\left(\lceil\log_2(1+L-H)\rceil^2,
 \min_{\ell\ge1,\ p_\ell\le b}(\ell-1+p_\ell)\right).
$$

Indeed $p_\ell=0$ once the entire function admits that class limit, certainly at $\ell=n$. A packing budget $j$ suffices whenever it covers the corresponding packing number. The exception trial suffices at $a\ge L-H$. The end of the loop is therefore safe. Let $T$ be the minimum of $T_0$ and any of the following sufficient costs in the [fourth paper](restrictions.pdf).

1. Use $kh$ if some exact tree of size at most $s$ has all its internal residuals exactly represented using $k$ subsets as above.
2. Use $k(1+b+j)$ if an $s$-leaf comparator truncated at $\min(n,\lceil\log_2(4s/\epsilon)\rceil)$ admits the approximate representatives of Theorem 1.1 with the deterministic Fourier condition. Their total depth-weighted discrepancy must be at most $\epsilon/4$.

Both new trials return at most $s$ leaves on success. No additional condition is needed for the $T_0$ bound. Summing the trials gives $2^{O(1+T)}\operatorname{poly}(n,s,1/\epsilon)$ total time. This is polynomial for $T=O(\log(2+ns/\epsilon))$. For the pair and four-bit trials the depth is at most $4b+3(17b+\lceil\log_2(1/\epsilon)\rceil)$. For a certificate trial with $r\le1+b$ there are at most $s\,2^{3(r+\lceil\log_2(8/\epsilon)\rceil)}$ leaves. These bounds count every occurrence. For the strongest individual guarantees, including at most $s$ leaves when $L=H$, use the [specific entry points](code/README.md).

## Evidence and limitations

* The [statement and reduction audit](literature.md) explains why the prior conditional obstruction for general targets does not settle this milestone. The [previous project](../README.md) and the papers retain the original credits.
* [Verification and contributions](verification.md) distinguish mathematical proofs, computational evidence, AI review and the [Lean 4 coverage](lean/README.md). The manuscripts are unrefereed. No arXiv submission is claimed.
* The [executable checks](code/README.md) cover every increasing truth table through five variables, a separate six-bit census, greedy counterexamples and very small-probability branches.
* The [remaining problem](research.md) identifies the unproved step, a testable direction and its failure cases.
