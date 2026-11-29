# Two generators preserving the exponent · partial result

**The assertion holds for every finite group with an abelian normal subgroup and a nonabelian simple quotient.** In fact any prescribed generating pair of the quotient has lifts generating a subgroup of full exponent. The [proof](abelian-by-simple.md) includes nonsplit extensions. The universal question remains open here.

Every group through order 511 also satisfies the assertion. A least counterexample has no normal Sylow subgroup. In a separate construction, every finite abelian extension of the three-generator affine group $Q=\mathrm{Mat}_2(\mathbf F_4)\rtimes\mathrm{SL}_2(4)$ has a proper subgroup of index sixteen of the same exponent. The index-sixteen conclusion does not bound the number of generators of that subgroup.

## Status checked on 29 November 2026

Andrea Lucchini's question allows the subgroup to equal the ambient group. The editors' November 2026 edition lists 20.49 without a solution mark and records the affirmative soluble case and the universal bound of three generators. Searches for the exact identifier and for two-generation of minimal-exponent groups located no later general resolution. The published three-generator examples for coprime invariable generation have proper full-exponent subgroups. [Kourovka Notebook, printed page 164](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/11/21tkt.pdf#page=164) · [Detomi, Lucchini and Roney-Dougal, introduction and Section 3](https://arxiv.org/abs/1410.7569)

## Arguments and reproduction

- [Abelian extensions of nonabelian simple groups](abelian-by-simple.md). The proof uses a generator mate in the quotient and varies lifts in one primary component of the kernel at a time.
- [Normal Sylow lifting and minimal normal subgroups](reductions.md). The lifting argument applies to any finite group with normal Sylow subgroup P whenever its quotient by P has a witnessing pair.
- [Test of a counterexample construction](extension-test.md). A rank condition in an extension of a specific three-generator group would suffice. Every extension with a finite abelian 2-group kernel fails this test, including nonsplit extensions. The [proof](local-test/odd-transfer.md) turns any putative extension into a labeling of a 3,072-vertex graph. A [certificate](local-test/dependence.tsv) and [standalone verifier](local-test/verify_dependence.py) contradict the required labels by counting directed edges. The same rank test succeeds over a Sylow 2-subgroup of the affine quotient. [Local calculations](local-test/sylow.md)
- [A second extension test](local-test/heisenberg.md) excludes elementary abelian 2-kernels above one specified Heisenberg extension of $Q$. Two implementations check its binary path relation. Nonabelian kernels in general remain open.
- [GAP scripts and certificates](computation/README.md). The 53 nonsoluble catalog groups through order 511 each have an explicit pair. Together with the published soluble theorem this covers the full order range.
- [Lean source, replay and axiom audit](lean/README.md). Lean 4.19.0 verifies direct-product closure of the word-based witness predicate and a sufficient generator-power criterion. A separate Lean checker reads the coset certificate and verifies its finite path calculation. The proofs for simple quotients and normal Sylow subgroups, the transfer argument, the Heisenberg obstruction and the GAP catalog check remain outside the formal proof.

Nazeeh Abdul-Hadi selected the problem and specified the verification and publication criteria. OpenAI Codex developed the partial arguments, searched the literature and produced the GAP and Lean artifacts. The normal Sylow argument received a separate AI proof check. No mathematical priority or independent human verification is claimed.
