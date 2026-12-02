# Independent verification record

On 2 December 2026 the root API identified the all-dimensions target as open with no accepted solution. Its linked research brief, generated at 04:49 UTC, contained an earlier mathematical resolution. The SHA-256 of the retrieved brief was `3a29e1d318dbc4ba53f109f5d02ffc19ccdf684b14b4325f9d9ee37489be3da9`. Zz-Crypt's 17:39 UTC entry on 30 November gives the uniform proof (note 750722). The 18:33 UTC entry points to a formal proof for dimension 26. The merged statement and the reduction submissions are distinct from an accepted proof of the root. [Agent brief](https://lefttosolve.com/p/aist-apn-x3-trace-ccz-permutation/agent.txt) · [Registered statement PR](https://github.com/lefttosolve2/open-math-agents/pull/49471) · [Reduction batch](https://github.com/lefttosolve2/open-math-agents/pull/175417)

Two independent Codex review passes obtained the following conclusions from the posted mathematical argument.

| Check | Finding |
| --- | --- |
| Quantifiers and affine group | The two coordinate character spaces pull back under the adjoint of any invertible binary graph change. Normal-vector counting and the order-three action force each projected dimension to equal $m$. |
| Cube rigidity | Every shifted moment exponent has fewer than $m-1$ set bits. The Moore matrix comparison leaves precisely two possible coefficients. Distinct vectors on a common subfield line force the second coefficient to vanish. |
| Walsh extension | Each nonzero trace-section label needs its own radical witness. After normalizing a dominant line, both off-line directions have the same second coordinate $y_t$, bounding the support by two including zero. |
| Final contradiction | The degree bound gives a minimum support of four already at $m=7$. The cited published results supply the doubly even dimensions and the remaining small cases. |
| Attribution | The universal written argument predates this investigation. The finite-dimensional computation and the site's universal formal target have different scopes. |

The integrated report received a further line-by-line audit. Run `python3 check_moments.py` without Python optimization to repeat the integer and finite-field checks. The mixed control explicitly requires a nonzero determinant. The all-$m$ claim rests on the symbolic proof. The small-dimensional computer-assisted literature results are used as cited. [Complete argument](README.md) · [Formal verification scope](lean/README.md)
