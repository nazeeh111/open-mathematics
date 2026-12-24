# Distortion, energy and clipped least squares in dimension four

The paper *Optimal distortion and least-squares stability for seven real measurements* treats three constrained problems at the real injectivity threshold. The optimizer changes with the objective. Use the following commands in the problem directory or the extracted `anc/` directory.

## Exact checks

```sh
python3 -B -O four/verify.py
python3 -B -O criteria/check.py
python3 -B -O design/certify.py criteria/row-k-direction.json
python3 -B -O design/independent.py criteria/row-k-direction.json
python3 -B -O decoder/check_amplify.py --direct criteria/row-k-gain.json
```

The first command checks the previously determined optimum under individual row constraints. The second checks the new results using integer arithmetic and standard Python 3.11 or later. It reuses the sign, interval and rank-four utilities in the sibling `four/` directory. No optimizer, external solver, or numerical linear algebra is used for these proofs.

For each of eleven determinant sign classes the `ortho` files certify the best score with orthonormal columns. Its reciprocal minimizes the distortion. The `trace` files certify the best score with total squared row lengths at most seven, determining the minimum least-squares amplification for the same budget as well. The winning class in both lists is 6. The `clipped` certificate covers the winner for the individual row bounds. The energy comparisons exclude all ten remaining classes for this last objective.

Each record lists active blocks, a root center, pivot indices in the logarithmic identities, and multiplier data. The 22 pivot values are solved again from the other 83 entries at the isolated root. The verifier also confirms the reported numerical brackets. See Section 5 for the precise polynomial and interval conventions.

## Using a design

The rounded row-constrained least-squares design is given by [integer directions](row-k-direction.json). Divide each row by its Euclidean length. Its [amplification record](row-k-gain.json) uses the identical directions. The last three commands above check all 35 bases for this example. They give

$$
0.184407191653<\omega\le0.184407191654,\qquad
10.759949797414\le K<10.759949797415 .
$$

Thus $K$ is within $5\times10^{-12}$ of the globally smallest value at the same row budget. The amplitude score is lower than that of the $\omega$-optimal design.

For numerical matrices, install the versions listed in `requirements.txt`. The following commands print a 7-by-4 matrix as JSON. The algebraic roots and the metric transformations in the paper define the exact optimizers. The printed doubles are for experiments.

```sh
python3 -B criteria/realize.py ortho
python3 -B criteria/realize.py trace
python3 -B criteria/realize.py trace-k
python3 -B criteria/realize.py clipped
```

The two least-squares exports use a Cholesky factor to implement the change of metric. Do not normalize the rows of `ortho`, `trace` or `trace-k` if the stated objective is wanted.

## Regenerating certificates

```sh
python3 -B criteria/generate.py --classes 6 --folder .runs/criteria
python3 -B criteria/generate.py --folder .runs/criteria
python3 -B -O criteria/check.py --folder .runs/criteria
```

The generator starts from the earlier certificates in `four/certificates`. It fits the signed singular values or solves the corrected equilibrium equations, refines the candidate roots and searches for a linear combination of the three-term relations. The integer checker verifies a result before it becomes a checkpoint. The same command rechecks completed classes and continues with missing ones. Optimizer behavior and viable multiplier choices can vary with the numerical libraries. Use the supplied files to reproduce the stated proof without regenerating any estimates.
