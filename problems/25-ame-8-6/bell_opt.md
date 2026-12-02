# Continuous optimization of the Bell-label phases

The code, Weyl conventions, and quadratic starting tensor are the same as in [the exact Bell-label phase test](bell_search.md). The optimizer allows an independent real angle for each of the 1,296 codewords and uses its unit-modulus exponential as the phase. It keeps all codewords and their equal magnitudes.

For a balanced cut $A$, let $F_A$ be its flattening and let $U_A=36F_A$. The objective is
$$
 R=\sum_{A\mid B}\frac{\|U_AU_A^\dagger-I\|_F^2}{1296}
  =\sum_{A\mid B}(1296\operatorname{Tr}\rho_A^2-1).
$$
This vanishes exactly when all 35 unordered balanced cuts are perfect.

With two intact pairs on each side, the contribution is zero for every phase assignment. With one intact pair on each side, let $r$ be the overlap sum for a fixed row label and nonzero displacement. The cut's contribution is the sum of $|r|^2/36^3$ over those labels and displacements. If all pairs split, expand the Gram operator in its orthogonal Weyl basis. The cut's contribution is the sum of $|r|^2/1296^2$ over nonzero displacements. The code precomputes the displacement table and differentiates the resulting squared complex residuals analytically. It checks one gradient coordinate against a central finite difference before taking any optimizer steps.

The independent dense verifier constructs the computational-basis tensor from its Bell expansion and forms all 35 row Gram matrices with Accelerate. It does not use the displacement residual or its weights.

## Reproduction

From this directory, use Clang and the macOS Accelerate framework.

~~~sh
clang++ -O3 -std=c++17 bell_opt.cpp -o /private/tmp/bell-opt
clang++ -O3 -std=c++17 bell_opt_verify.cpp -framework Accelerate -o /private/tmp/bell-opt-verify
/private/tmp/bell-opt 25 400 1.5 bell_opt_seed25.txt
/private/tmp/bell-opt --verify bell_opt_seed25.txt
/private/tmp/bell-opt-verify bell_opt_seed25.txt
~~~

Initialization adds independent Gaussian noise of standard deviation 1.5 radians to the reference angles, using seed 25 and the local libc++ implementation of the normal distribution. Adam uses $\beta_1=0.9$, $\beta_2=0.999$, denominator offset $10^{-10}$, and a cosine learning-rate schedule from 0.09 toward 0.018. The saved phase vector makes verification independent of the implementation of the seeded random draw.

The phase file is ordered lexicographically by the binary coefficient tuple, then by the ternary coefficient tuple, both in the order $(a_x,a_z,b_x,b_z)$.

## Numerical results

| Phase assignment | Sum of cut residuals | Worst cut residual | Cuts below $10^{-20}$ |
|---|---:|---:|---:|
| Quadratic reference | 117 | 35 | 28 |
| Perturbed initialization | 32.539843668275 | | |
| 150 steps | 20.171414607720 | 0.661032856100 | 3 |
| 400 steps, best iterate | 19.740299758749 | 0.666994144074 | 3 |

The threshold counts exact zeros to numerical tolerance. For the optimized checkpoint, the three perfect cuts are the ones with two intact Bell pairs on each side, which hold for every phase assignment. The optimization traded perfect cuts for smaller collective error. This finite run reached a positive residual and supplies no nonexistence result.

The dense verifier agreed to all displayed digits on the reference, the 150-step checkpoint, and the saved 400-step checkpoint. The final analytic gradient norm was $0.0048383466357851$, so the run also supplies no certificate of stationarity.

## Worst-cut optimization

The minimax mode warm-starts from the saved phases and replaces the summed objective by a log-sum-exp over the 32 nonstructural cut residuals. It computes the gradient of each cut and averages those gradients with their softmax weights. Inverse temperature increases geometrically from 35 to 350, and Adam's cosine learning rate falls from 0.025 toward 0.0025. Every improvement in the actual maximum cut residual is saved atomically.

~~~sh
/private/tmp/bell-opt --minimax bell_opt_seed25.txt 160 bell_opt_minimax25.txt 35 350 .025
/private/tmp/bell-opt-verify bell_opt_minimax25.txt
~~~

The 160-step run reached a maximum residual of $0.617407437788$ and a summed residual of $19.734628855224$. The maximum is below $2/3$ on all 35 cuts. The three structurally exact cuts are preserved, and the other 32 average approximately $0.616707$. The run did not reach a maximum below $0.6$.

The independent dense Gram verifier returned a maximum of $0.61740743778767$ and a sum of $19.734628855223$, with three perfect cuts to tolerance.
