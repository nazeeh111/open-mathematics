# Palomar submission projects

Each directory is one Comparator project for one result. The toolchain is
`leanprover/lean4:v4.37.0`, which is at least Palomar's minimum
`v4.35.0-rc2` (where `lake comparator` ships) and is the stable pin used by
the Palomar starter template.

From a project directory:

```sh
lake build
lake comparator
```

`lake comparator` checks that every name in `comparator.json` has the same
type in `Challenge.lean` and in `Solution.lean`, and that the solution proof
uses only `propext`, `Quot.sound`, and `Classical.choice`. Both projects
here pass that check, including the default bubblewrap sandbox.

## Included

| Directory | Compared theorems |
| --- | --- |
| `relation-algebra-61-65` | `RA6165.smaller_than_27` |
| `state-avoidance` | `StateAvoidance.Counterexample.conjectureFalse`, `StateAvoidance.Counterexample.avoidanceLowerBound` |

## How Palomar wants this submitted

Palomar does not take a pull request from the submitter. The binding
instructions are the [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
and the agent protocol at <https://submit.palomar-registry.org/llms.txt>.
One Comparator configuration is one submission. For each directory above,
on the public commit of this repository:

- repository: `nazeeh111/open-mathematics`
- commit: the full 40-character SHA (`git rev-parse HEAD`)
- project path: `palomar/<directory>`
- Comparator path: `palomar/<directory>/comparator.json`
- metadata path: `palomar/<directory>/formalization.yaml`

The metadata path may be omitted on the form when it is the conventional
`formalization.yaml` inside the selected project. The agent API still requires
`comparator_config_path`. Do not send a branch name or a tag in place of the
SHA. Do not drive the browser sign-in. The agent write-access proof is a tag
`palomar-verify-<challenge>` at that commit, plus a secret gist of the same
challenge, as specified in `llms.txt`. Registration is a separate later step,
and only after the review has been shown to the author.

This repository has no root `LICENSE` file. Palomar requires exactly one
complete licence text at the repository root, and `project.license` must be
the SPDX identifier the detector reports. The `Apache-2.0` value in these
metadata files is not a licence grant. Add a root licence and set the field
to match it before intake. No licence file in this tree was edited.

## Not submitted

- **Prophet two-choice horizon monotonicity.** The end-to-end proof is
  `Prophet58.IID.two_choice` and the companion theorems in
  `problems/22-multi-unit-prophet-inequality/monotonicity/lean/Prophet58/PairComplete.lean`
  at `81a59f8e7696eb99922a8192f31dbc5bd712c091` on `prophet-two-choice-pilot`.
  It is not on `main`. The project is 272 Lean modules on Lean 4.19.0 and
  Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, older than Palomar's
  minimum. It was not rebuilt on v4.37.0.
- **Latin-square imbalance.** The lower bound, equality criterion, and the
  order-82, order-97, and through-85 certificates are proved in
  `problems/30-latin-square-imbalance/lean` on Lean 4.19.0. On Mathlib
  v4.37.0, `Fin n` no longer has `AddGroup`, so `Cyclic.sound` does not
  typecheck. The modular rewrite of that construction was not finished, so
  the certificates were not rechecked.
- **Qubit battery locality** (`open-physics`, `Battery.Qubit.theorem_1_1`).
  The theorem is end-to-end for qubit batteries on Lean 4.19.0, in about 51
  modules. It was not rebuilt on v4.37.0. The higher-dimensional remark is
  not formalized.
- **Map folding.** The NP-completeness claim is Lean-checked in a one-tape
  machine model (`ThreeRows.Bounded.Tableau.np_complete`). The equivalence of
  that model with ordinary NP is a written argument, not a compared theorem.
- **Five-cut tangrams.** The repository says the Lean build has not been
  independently reproduced.
- **Real GTZ.** The geometric bound is an implication from a positive run of
  the integer search (`0 < GTZ.Grid.check 121`). The kernel checks the
  implication. The search count is not itself a kernel theorem.
- **Decision trees.** The headline parity-extension theorem is not an
  end-to-end Lean proof. Lean checks supporting lemmas. The conditional
  barriers take hypotheses that are not proved here.
