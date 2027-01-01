# TOPP 55 · Research handoff

**Open as of 1 January 2027.** The input is five positive binary integers $A,B,a,b,n$. Each tile may translate freely and independently take either axis-parallel orientation. Boundaries may touch. The question is whether every yes input has a polynomial-length certificate with a deterministic polynomial-time verifier. See [TOPP](https://topp.openproblem.net/p55) and the [source review](prior-work.md).

## What survives scrutiny

1. [The quasilinear bound](quasilinear.pdf), Theorem 1.1, gives a certificate on **every feasible input**, even with two exponentially long walls. Its length is $O((K+1)\log(K+2))$ bits in the normalized unused area $K$. Verification is polynomial in the input and word lengths. The proof uses a [removable width period](phase-peeling.md), arithmetic reduction, and reconstruction from selected rows and columns. The precise word and rejection rules matter. [Replay it](quasilinear.md).
2. [Least waste](least-waste.pdf), Theorem 1.1 and Corollary 4.1, replaces $K$ by the smallest integer waste $\kappa$ obtainable while keeping the same fitting pairs on both walls. No certificate bits pay for this reduction. If at most one orientation fits, a direct count suffices. The combined bound proves NP membership when $\kappa$ is polynomial in input length. [Inspect the example](least-waste.md).
3. The [Lean proofs](least-lean.md) cover the scale transfer, minimum for feasible counts and a **different** complete reader on real placements with a larger allowance. Its completion search can be exponential. The quasilinear bound and efficient verification are written proofs. [Replays](verification.md) test the implementations separately.

## Why stop here

There is no polynomial bound on $\kappa$ in the bit length. Theorem 1.2 gives feasible inputs of length $O(\log k)$ with $\kappa=k-1$. In every optimum even a one-way change of dimensions preserving fits into the target leaves a sampled permutation matrix of vacancies. Covering the vacancies exactly by products of horizontal and vertical sets takes exponentially many products. Writing the vacancy indicator as a sum of terms $f_i(x)g_i(y)$ has the same limitation over every field. **The same example has a short formula using both indices together.** There is no lower bound here on general NP witnesses.

Other shortcuts have concrete failures. Changing dimensions after each cut does not make the specified [recursive chains](recursive-chains.pdf) complete. A half-integral covering of a prescribed region can have the correct orientation totals yet no exact tiling chosen from its support. See Propositions 6.1 and 6.3 of [Least waste](least-waste.pdf). A prescribed region is extra information absent from TOPP 55. Benchmark counts and successes of restricted readers cannot establish completeness.

## What would justify reopening

A candidate must address the existence of **some** short witness for every feasible count, especially the last attainable tile with exponentially many gaps. One useful target is a normal form coupling the two coordinates, with a polynomial bound on the number and bit sizes of its pieces, and a way to check containment, disjointness and count without iterating over their copies. An independent upper-bound argument meeting a constructive lower bound on all remaining inputs would also suffice. Conversely a hardness argument must apply to the five integers alone and actually separate the decision problem from NP under stated assumptions.

The [paper index](PAPERS.md) keeps the supporting results and their individual scopes. No further finite search is a substitute for this missing step.
