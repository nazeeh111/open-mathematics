# Rank-dependent split-moment tests

The split two-copy relaxation gives Schmidt rank at least six across the eight-qubit versus eight-qutrit bipartition. The following additional necessary constraints are feasible at rank six. They therefore give no stronger rank bound.

## Averaged conditional purities

If the original Schmidt rank is at most \(r\), local postselection leaves the rank at most \(r\). Take independent Haar rank-one postselections on a binary site subset \(B\) and on a ternary site subset \(T\). For each outcome, let \(\tau\) be the unnormalized reduced state on the surviving binary sites. Then \(r\operatorname{Tr}(\tau^2)\ge(\operatorname{Tr}\tau)^2\). Averaging the two-copy rank-one projectors gives a positive multiple of identity plus swap. The resulting moment inequality is
\[
\sum_{I\subseteq B,J\subseteq T}
\big(r\,p(B^c\cup I,J)-p(I,J)\big)\ge0,
\]
where \(p(S,T)\) denotes the split-subsystem purity. With a single joint Haar postselection on \(B\), the sum over \(I\) contains only \(I=\varnothing,B\). The same rule holds independently on \(T\). The verifier checks all four combinations of individual and joint postselection, and both choices of the reduced side.

## Reduction inequalities

For a pure state \(\rho\) of Schmidt rank at most \(r\) across a bipartition with binary marginal \(\sigma_B\),
\[
r\sigma_B\otimes I_T-\rho\succeq0.
\]
Indeed, applying \(\sigma_B^{-1/2}\) on its support gives a vector whose squared norm is the Schmidt rank. Tensor the inequality with a second copy of \(\rho\), optionally transpose that copy, and apply the same local unitary twirl as in the split two-copy relaxation. The left hand side before subtraction becomes \(r W_B\otimes I_{T_1T_2}/3^8\), where \(W_B\) is the twirled two-copy binary marginal, with the corresponding partial transpose included if used. Check each eigenvalue in the swap or partial-transpose sectors. The verifier also applies this argument with binary and ternary interchanged.

For the raw split Fourier rows of [the split relaxation](split_purity.md), the reduction coefficients are as follows. For swap inventory \((a,b,c,d)\) in order \(++,+-,-+,--\), the factors multiplying the raw binary and ternary marginal rows are \(2^{8+a+c}\) and \(3^{a+b}\). These follow from the discarded sector ranks \((6,3)\) and \((3,1)\) and the discarded one-copy dimensions. For the partial-transpose rows the analogous factors are \(8^8\) and \(3^8\), from their one-site eigenvalue denominators. Each full row is subtracted from \(r\) times the corresponding scaled marginal row.

Run `python3 -B rank_filter.py` to verify one rational assignment against all the inequalities for \(r=6,7,8\), including the original split relaxation. Its split purity is \(1/6\). The assignment establishes feasibility only for the tested moment constraints.
