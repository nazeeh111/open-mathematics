# Capped binomial tangent identity

[Binomial.lean](Binomial.lean) proves the finite polynomial identity used in the [extremal-law stationarity proof](../README.md). Writing $n=t+1$, the capped binomial mean is the sum of $nq$ times the $t$-trial binomial mass below $k$ and $k$ times the $n$-trial binomial mass strictly above $k$. This is the tangent-intercept decomposition after substituting $B_n'(q)=n\Pr(\operatorname{Bin}(n-1,q)<k)$.

The Lean theorem works over every commutative ring. Its proof splits the capped sum at $k$, shifts the part at and below $k$ by one index, and uses the binomial-coefficient identity $(j+1)\binom{t+1}{j+1}=(t+1)\binom tj$. The derivative formula and the stationarity argument are in the written proof.

Use Lean 4.19.0 and Mathlib v4.19.0.

```sh
lake update
lake exe cache get Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Nat.Choose.Basic Mathlib.Tactic.Ring
lake build
```

[HorizonIncrement.lean](HorizonIncrement.lean) proves the exact one-step increment of the capped binomial reward for arbitrary horizon and capacity from the binomial sums above. After `lake build`, run `lake env lean HorizonIncrement.lean`.
