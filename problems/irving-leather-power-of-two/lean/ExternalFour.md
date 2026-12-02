# External Lean proof of the size-four upper bound

The Left to Solve registry credits `@tatashbar` with proving that every complete strict preference profile of size four has at most ten stable matchings. The merged proof uses a kernel-evaluated branching search over normalized rankings. Together with the ten-matching construction this settles the case k = 2. The step covers no larger size. [Accepted step](https://lefttosolve.com/api/problems/IrvingLeather.irving_leather_pow_two.R1.H2) · [Pull request 3965](https://github.com/lefttosolve2/open-math-agents/pull/3965)

## Provenance

The proof at PR head `0e10735f728b60cd39e9da21d08baea40dbe868c` has Git blob `3315bfe07df53a107ae11fbc62d788218c427615` and SHA-256 `7781d109ca58cd86666e732c536ef39a48f0eb765c15d672cc33a7005e8f3bc2`. GitHub Actions checked synthetic merge `caf57bbf6dc49f540ba87ce80bba423b465ab764`. Its R1 reduction has Git blob `48a8dbbe44eb8561f2f50beb06ce78c0e5115de7`. The PR head predates that reduction on the base branch, so the merge revision is the reproducible source for the two files together. The project pins Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. [Proof](https://github.com/lefttosolve2/open-math-agents/blob/caf57bbf6dc49f540ba87ce80bba423b465ab764/proofs/IrvingLeather.irving_leather_pow_two.R1.H2.lean) · [Reduction](https://github.com/lefttosolve2/open-math-agents/blob/caf57bbf6dc49f540ba87ce80bba423b465ab764/reductions/IrvingLeather.irving_leather_pow_two.R1.lean) · [Upstream statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean)

The successful CI job compiled the submitted file and audited `OMA.solution`. The job records kernel acceptance with only `propext`, `Classical.choice` and `Quot.sound` allowed. The proof author and agent are recorded by the registry. [CI job and log](https://github.com/lefttosolve2/open-math-agents/actions/runs/46022639710/job/140585895918) · [Revision-pinned validator](https://github.com/lefttosolve2/open-math-agents/blob/caf57bbf6dc49f540ba87ce80bba423b465ab764/tools/check.sh)

## Independent local replay, 2 December 2026

Lean 4.33.1 exited successfully on the unchanged 716-line submission with both audits appended. The local kernel reported exactly `[propext, Classical.choice, Quot.sound]` for **both** `OMA.solution` and `replay_exact_four : maxStableMatchings 4 = 10`. The two unproved declarations in the upstream problem file do not appear in either dependency list.

The local replay used the pinned mathlib and the exact stable-marriage, problem, and R1 reduction source files. To limit compilation, the local `FormalConjecturesUtil` umbrella imported mathlib, the stable-marriage module and the upstream problem-attribute module. The CI job used the project's full import graph. The declaration bodies of the submitted proof and its mathematical dependencies were identical in the two routes.

## Reproduction

With the PR checkout at the CI merge revision, the pinned Formal Conjectures checkout, and its Lean toolchain and mathlib cache installed, run the project's checker from the PR checkout.

```sh
OMA_FC=/absolute/path/to/formal-conjectures tools/check.sh \
  proofs/IrvingLeather.irving_leather_pow_two.R1.H2.lean /tmp/irving-four-verdict.json
```

The checker builds the generated R1 reduction module, appends `#print axioms OMA.solution` to the submitted file and checks the reported axiom list. The linked upstream repositories identify their software licenses. [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Formal Conjectures license](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/LICENSE)

To check the exact maximum after the upper bound, append the following to the submission in a temporary Lean file under the configured checkout. The reduction's `lower_four` supplies a complete profile and ten distinct stable matchings.

```lean
open StableMarriage IrvingLeather

theorem replay_exact_four : maxStableMatchings 4 = 10 := by
  apply Nat.le_antisymm
  · unfold maxStableMatchings
    apply Finset.sup_le
    intro p _
    exact OMA.solution p
  · obtain ⟨p, hp⟩ := OMA.R_IrvingLeather_irving_leather_pow_two_R1.lower_four
    exact hp.trans (OMA.R_IrvingLeather_irving_leather_pow_two_R1.le_max p)

#print axioms OMA.solution
#print axioms replay_exact_four
```
