# A nowhere-zero point in a linear mapping

Read [Answers.lean](Answers.lean) first. Its two conclusions are stated using the original matrix and one vector. The matrix product is `A.mulVec x`. Invertibility is expressed by `IsUnit A`, or equivalently by the determinant being a unit. The index type `Fin n` has exactly $n$ elements. It can be empty.

* **All finite fields of order at least four.** `NowhereZero.answer` gives a vector $x$ such that each $x_i$ and each $(Ax)_i$ is nonzero. [Original.lean](Original.lean) also proves `NowhereZero.affine` with one prescribed forbidden value at every input and output coordinate. The two forbidden vectors are arbitrary and may differ.
* **Any field of order five.** `NowhereZero.five_extra` excludes one further equation $v\cdot x=c$ for any nonzero row $v$. In particular no proper affine hyperplane can contain all the witnesses. [Transport.lean](Transport.lean) proves that these conditions survive a change of field representation.
* **Polynomial and counting statements over $\mathbb F_5$.** [Consequences.lean](Consequences.lean) proves that the product of two bases survives multiplication by every nonzero linear form modulo fifth powers. It proves affine spanning, interpolation of degree one and lower bounds for both counts. For $2n=3a+r$ with $0\le r<3$, the first count is at least $\max(n+1,4^a(r+1))$. For the second use $2n-1=3a+r$ and the bound $4^a(r+1)$.
* **Sharpness.** [Blocks.lean](Blocks.lean) verifies examples attaining both minima in Table 1 over `ZMod 5`. It computes the one- and two-dimensional counts directly in the kernel and proves that adjoining another block multiplies the counts. [Next.lean](Next.lean) constructs examples attaining both second counts together in each dimension. [Low.lean](Low.lean) proves the lower bounds of 24 and 64 by a second argument that does not use the public cohomology proof. [Sharp.lean](Sharp.lean) proves both minima through dimension four using the grid bound for the other six entries.

The equality classifications, the gap and distribution results, and the lower bounds in dimensions five through eight have written proofs. [NumberChecks.lean](NumberChecks.lean) formally checks the arithmetic of the twelve rows in Table 2, the signed corrections in the final seventeen-label calculation and the integer inequalities used in the final joint count of relations. It also checks the stronger character estimate for ten labels in rank five. [OddNumbers.lean](OddNumbers.lean) checks the rank-five bound for eleven labels and evaluates both rows of the three-dimensional frequency table in Appendix F on all 64 inputs with no zero coordinate and all 125 targets. The last computation uses no axioms. The higher-dimensional case analysis, the proof that the character estimates apply and the packing inequality are in the paper. This development also leaves the product theorem over other fields of characteristic five and general degree $q-4$ interpolation to the written proofs.

## Reproduce the proof

The [toolchain](lean-toolchain) is Lean 4.33.1. The [manifest](lake-manifest.json) pins mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and lists its dependencies. With Lean and Lake available, run these commands from this directory. Use a **new** output directory for each run.

```sh
lake exe cache get
lake env python3 -IB replay.py ./verified
```

The first command fetches missing dependencies and the mathlib cache. With this compiler on `PATH` and the corresponding compiled mathlib and dependencies on `LEAN_PATH`, one can run `python3 -IB replay.py ./verified` directly. The driver uses Python 3.11 or later and needs no network for the proof. The upstream compilation can take time. Use `-j 1` on a memory-constrained machine.

[The driver](replay.py) creates the output directory, checks the source list and the pinned upstream hash, writes the exact inputs there and compiles them in dependency order. The public proof emits linter warnings. For the local modules warnings are errors. Logs and compiled objects stay in the output directory. The driver checks the names and number of the axiom reports and rejects any dependency outside `propext`, `Classical.choice` and `Quot.sound`. An absent or duplicate report is an error. The expected final line is

```text
Checked 30 compilation units and 105 axiom reports.
```

### Inspect the dependencies

The [transcript](axioms.txt) contains the 105 lines printed by Lean, sorted by theorem name. For the three main statements, `propext` means logically equivalent propositions are equal, `Classical.choice` selects an element of a nonempty type and `Quot.sound` identifies equivalent representatives in a quotient. These are the standard foundations used in the proof. No theorem in the transcript assumes the conjecture or a separate statement about these matrices.

After a fresh build, compare the logs with the transcript.

```sh
grep -h "^'" verified/*.log | LC_ALL=C sort | cmp - axioms.txt
```

For a separate kernel replay of the resulting objects, run the following from this directory. This can take considerably longer than the transcript check. Each call checks the declarations of one module against its imports. It uses the installed Lean and mathlib libraries.

```sh
lake env sh -eu -c '
  export LEAN_PATH="$PWD/verified:$LEAN_PATH" LEAN_NUM_THREADS=1
  for file in verified/*.olean
  do
    leanchecker --verbose "$(basename "$file" .olean)"
  done
'
```

## Which argument is formalized?

The unrestricted theorem is due to [Guoqing Wang and Wenkai Yang](https://hexagonmath.org/pdf/2612.08926v1). [The public Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/389164) by **yhay81** proves it including the cohomological estimate in characteristic five. We use that estimate as a proved theorem. In the upstream notation `AJT.mm` is the estimate at five, `AJT.mF` is its analogue at larger primes, `AJT.kv` is the deficiency-zero selection argument, `AJT.jX` returns to an affine matrix and `AJT.lU` handles proper prime powers.

There are two checks of the homogeneous conclusion. The first simply substitutes $y=Ax$ in the public theorem. The second assembles the affine assertion from the prime and proper-extension results and then sets both forbidden vectors to zero. They share the Wang–Yang proof.

For the additional excluded equation, the new argument uses one extra copy at a particular stage. The following route through the files follows the mathematical proof.

| Step | Lean sources and their role |
|---|---|
| Pass to relations | [DualCount](DualCount.lean), [DualDensity](DualDensity.lean) and [RelationTransfer](RelationTransfer.lean) turn a bound of $2\dim S+1$ labels in every subspace $S$ into a deficiency bound for a list of relation columns. |
| Choose the direction | [Deficiency](Deficiency.lean) and [Coordinate](Coordinate.lean) choose coordinates so projecting along the last axis removes the deficiency. |
| Keep one copy | [Top](Top.lean) adapts the public top-degree proof. It stops with one extra copy, where the strict inequality still holds. |
| Replace that copy | [Temporary](Temporary.lean) uses the span of the unused original labels. [Indexed](Indexed.lean) and [Selected](Selected.lean) retain the nonzero coefficient with every label used at most three times. |
| Return to the list | [Transpose](Transpose.lean), [Truncation](Truncation.lean), [Duality](Duality.lean) and [ListTheorem](ListTheorem.lean) prove the product theorem over `ZMod 5` for any finite list of nonzero forms with this subspace bound. |
| Evaluate on the grid | [GridTransfer](GridTransfer.lean) and [Consequences](Consequences.lean) give the matrix conclusions with arbitrary offsets. No coefficient certificate, geometric conjecture or successful search is supplied by the caller. |

## Provenance

The public [source at the merge commit](https://github.com/lefttosolve2/open-math-agents/blob/15bebe1643f6bbf5b1bcf75efe63c018504393c8/proofs/opg-a-nowhere-zero-point-in-a-linear-mapping.lean) is distributed under the [Apache License 2.0](upstream/LICENSE). See the [upstream notice](upstream/NOTICE). [WangYang.lean](upstream/WangYang.lean) marks the two lines removed, the platform's statement import and its final answer wrapper. The challenge statement is never imported.

[partition.py](partition.py) reconstructs the public bytes in memory for SHA-256 comparison against `74d6b1934dbd8bf19c18bd983c421b87a257798e1c6771a7388452bf5fe3a3c1`. It splits the proof at five command boundaries, reopening the namespace and notation in each file. Every mathematical declaration is retained once. The final section is compiled as `WangYang`. The wrapper and the source of the challenge play no part in the compilation.

Nazeeh Abdul-Hadi directed the mathematical investigation and requested independent checks and formal verification. OpenAI Codex developed the local Lean extensions, replay code and documentation. The earlier 4.19.0 certificate checks are a separate project. They need no files from this directory.
