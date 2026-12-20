# Prescribed pairings and four-edge cuts in even-cycle decompositions of quartic graphs

**Partial result. The investigation is paused.** [Markström’s question](https://arxiv.org/html/2611.41240v1#S7) remains open. No counterexample exists below order 31 by the [earlier order bound](../separators/). This paper gives new sufficient conditions and restrictions on a smallest counterexample.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Source and ancillary files](arxiv.tar.gz) · [Checks and credit](checks/record.md) · [Lean coverage](lean/) · [Remaining cases](#remaining-cases)

## Main results

A pairing at a vertex of a quartic graph groups the four incident edges into the two visits of a cycle partition. A splice deletes a vertex in each of two disjoint simple quartic graphs and matches their former neighbours by any bijection. A cut is nontrivial if it leaves at least two vertices on each side. It is cyclic if each side contains a cycle.

* [Theorems 1.1 and 3.1](graph.tex) let us prescribe any pairing at a chosen vertex of a connected simple quartic graph of even order with all cyclic cuts of size at least eight. The partition consists of simple cycles and every cycle avoiding the vertex is even. The two cycles through it may both be odd. The weighted theorem gives at least two pairings at odd order under its packing hypothesis.
* [Theorem 4.4 and Corollary 4.6](descent.tex) give a contraction rule. For a minimum-order counterexample with the packing count $\sigma\le5$, the even shore of every nontrivial four-edge cut would contain at least half the vertices rounded down. Its four cut ends would be distinct and two of them adjacent. Proposition 4.5 shows that the existence question has the same answer if one allows triangles provided a single vertex meets them all.
* [Theorem 5.2](join.tex) gives a partition into simple even cycles after splicing two simple quartic graphs of odd order and girth at least five when each has all nontrivial cuts of size at least six and $\tau_0\le3$. No partition of either input is assumed.
* [Theorem 5.3](join.tex) applies to trees of splices with one strong centre and even-order triangle-free atoms satisfying $\tau\le3$ at the other nodes. Every binary edge weighting of even total then has a partition into simple cycles of weight zero. The ordinary version permits additional leaves. This includes [examples](blocks.tex) where the dimension minus twice the matching number is arbitrarily large.
* [Section 6](blocks.tex) gives a 376-vertex example with eight disjoint four-edge shores. The [certificate](checks/cycles.json) lists 135 simple even cycles covering all 752 edges once. It is a positive example.

The three packing bounds serve different purposes. For $\sigma$ take disjoint connected sets with at least four vertices on each side. Count two for boundary four and one for boundary six going to three outside vertices twice each. For $\tau_0$ take disjoint connected sets with at least four vertices inside and two outside. Count one for boundary six with two edges sharing an outside endpoint. For $\tau$ use those same size conditions and the weight in equation (7), which can also count boundaries of sizes eight and ten. Each parameter is the maximum total over the eligible disjoint families.

## Remaining cases

Neither the odd-order exception to the prescribed pairing result nor the cases beyond the cut bounds have been eliminated. A contraction can create triangles at its new vertex. The two-copy construction controls that issue for existence, but it can increase the order. The conditions that force compatible path weights and disjoint paths in the gluing proofs have not been proved for every possible shore. See Section 7 and the [research index](../../../RESEARCH_PLAN.md#m37).

## Reproduction

With Python 3.12 or later and pdfLaTeX available, run the following in this directory.

```sh
python3 -B bundle.py
python3 -B checks/construct.py
python3 -B checks/replay.py
python3 -B checks/contacts.py
sh lean/verify.sh
```

The builder compares all archive members with their inputs, typesets the extracted LaTeX three times with shell escape disabled and checks the log. After extraction use `shasum -a 256 -c anc/SHA256SUMS` at the top level. The certificate and formal checks run from `anc/transitions/`. See the [complete list of tests](checks/README.md) and [formal verification](lean/README.md) for the stated versions and scope. The Lean proofs are partial. The analytic results in this paper require no new graph census.

[Problem and previous papers](../README.md)
