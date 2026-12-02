# Continuous search over the full rank-five isometry

The search uses the [rank-five construction](binary-symmetries.md) with a fixed simultaneous \(+1\) eigenspace \(K\). It generates its orthonormal computational-orbit basis by applying the five commuting stabilizer projectors. The variable \(V\) is a full \(6561\times8\) complex matrix constrained by \(V^\dagger V=I_8\). The eight columns are initialized by independently drawn complex normal entries followed by QR orthonormalization.

## Objective and gradient

For each of the 35 unordered four-versus-four cuts \(A\mid B\), assemble \(X\) as the \(81\times648\) reshaping of \(V\). The column index consists of the logical label and the ternary column indices. For each of the eight logical Pauli matrices \(L\) supported on the qubit side of \(A\), set
\[
 M_L=X(L^{\mathsf T}\otimes I_{81})X^\dagger.
\]
The physical \(A\) marginal has an orthogonal qubit-Pauli expansion with coefficients \(M_L/8\), so its normalized purity excess is
\[
 R_A=1296\operatorname{Tr}(\rho_A^2)-1
     =\frac{81}{64}\sum_L \|M_L\|_F^2-1.
\]
Other qubit Paulis on \(A\) have zero compression to the eigenspace. Since \(L^{\mathsf T}\) is Hermitian, the real Euclidean gradient in \(X\) is \(4(81/64)\sum_L M_LX(L^{\mathsf T}\otimes I)\). The search sums the gradients over cuts and uses Accelerate complex matrix multiplication for the contractions.

The update projects this gradient onto the tangent space by subtracting \(V\operatorname{Herm}(V^\dagger G)\). A backtracking line search accepts a sufficient decrease after a QR retraction implemented with modified Gram–Schmidt. A separate direct readback builds the full \(1296\times1296\) physical flattening for one cut from the binary basis and ternary amplitudes, then uses its dense Gram matrix to evaluate \(R_A\) without the logical compression formula.

## Reproduction

Run from this directory on macOS.

~~~sh
clang++ -O3 -std=c++17 -Wall -Wextra five_opt.cpp -framework Accelerate -o /private/tmp/five-opt
/private/tmp/five-opt 25 60 .15
~~~

The arguments are the random seed, number of accepted steps, and initial step size. The Gaussian draw uses the local libc++ implementation. The step is halved when its trial fails the line search and increased by a factor 1.04 after acceptance, with a cap of one. The default command regenerates the isometry deterministically under the same toolchain. Optional output path and rounding scale produce the integer coefficients for the [separately normalized exact near witness](five_near.md).

## Numerical results

| State | Sum of normalized cut residuals | Worst cut |
|---|---:|---:|
| Initial random isometry | 34.976930323752 | 1.0133960741099 |
| After 20 steps | 21.558771661595 | 0.62257460113024 |
| After 40 steps | 20.602846083829 | 0.59608071926333 |
| After 60 steps | 20.230999593368 | 0.58708354187601 |

At initialization, a central finite difference with step \(10^{-6}\) gave \(-0.311858030955\) for the tested imaginary coordinate, compared with analytic gradient \(-0.311858036031\). On the cut separating sites \(0,1,2,3\) from the others, the initial logical and dense physical calculations gave \(0.99807004113469\) and \(0.99807004113467\). Both final calculations gave \(0.57841818787967\). The largest entrywise error in \(V^\dagger V-I_8\) was \(4.88498\times10^{-15}\).

The worst-cut residual was below \(0.6\) by floating-point evaluation. This finite search did not find an AME state or establish a lower bound on the optimum.

## Riemannian conjugate-gradient refinement

The optional refinement regenerates the 60-step endpoint and continues with Polak–Ribiere-plus conjugate directions. It transports the old gradient and search direction by tangent projection, restarts every 30 steps or when the direction fails a descent test, and uses Armijo backtracking with the same QR retraction. Each trial computes the value and gradient together so an accepted evaluation can be reused at the next step.

~~~sh
/private/tmp/five-opt 25 60 .15 --rcg 200 .07
~~~

The final two arguments are the maximum number of extra accepted steps and the initial trial step size. An optional trailing output filename and rounding scale export the refined coefficients. The [published exact table](five_near.md) uses the 200-step refinement.

| Extra steps | Summed residual | Worst cut | Projected gradient norm |
|---:|---:|---:|---:|
| 0 | 20.230999593368 | 0.58708354187601 | 0.495797524392 |
| 40 | 19.539137586088 | 0.56557588951284 | 0.741579151953 |
| 100 | 19.428728927322 | 0.56145512630864 | 0.148304445035 |
| 150 | 19.322894483003 | 0.55916057325728 | 0.245214444882 |
| 200 | 19.288524562658 | 0.55673151793615 | 0.160269453794 |

The refinement took 93.574 seconds for 226 trial evaluations. At the endpoint, the direct physical readback for mask 15 gave 0.55494399452624, compared with 0.55494399452623 in the compressed calculation. The maximum entrywise isometry defect was \(3.33067\times10^{-15}\). The objective continued to decrease while the gradient norm fluctuated. The finite trajectory supplies neither a zero residual nor a stationarity certificate.
