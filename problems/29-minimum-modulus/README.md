# Minimum modulus for unique multiset sums

**Resolved by Robert Renneson.** For every $n\ge2$, the least cyclic order admitting a valid set is

$$
2^n-2^{\lfloor\log_2 n\rfloor}.
$$

This answers [Fonollosa’s Conjecture 1](https://arxiv.org/pdf/2607.08366v2#page=2) affirmatively. [Renneson’s preprint](https://hexagonmath.org/2612.01482v1) appeared on 12 December 2026. Renneson directed the project and credits OpenAI’s GPT-6.3 Astra with the arguments, manuscript, Lean formalization and computational checks. [Fonollosa’s repository](https://github.com/jarfo/min-modulus/blob/2f3bff3069327b420a1abff50858bcdc2688636f/README.md#conjecture-1-proved-by-renneson-2026) records an independent replay.

## Why the theorem applies

Let $A=\{a_1,\ldots,a_n\}$ in $\mathbb Z/N\mathbb Z$. Distinctness identifies every length-$n$ multiset on $A$ with its vector of nonnegative counts $k_i$ summing to $n$. In particular, zero counts and repeats are allowed. Uniqueness at $\sum_i a_i$ is exactly [condition (1) of the preprint](https://hexagonmath.org/pdf/2612.01482v1#page=1).

If $N\ge2^n$, the bound is immediate. Otherwise [Theorem 1.2](https://hexagonmath.org/pdf/2612.01482v1#page=2) gives $N=2^n-2^j$ for some integer $j\ge0$ with $2^j\le n$. Thus $j\le\lfloor\log_2 n\rfloor$, proving the lower bound for every cyclic set.

[Fonollosa’s binary construction](https://arxiv.org/abs/2607.08366v2) attains the bound using $2^i-1$ for $0\le i<n$. Fonollosa proved minimality for those fixed labels. Renneson proved it over all cyclic sets. [Michael Inal’s abelian minimum](https://github.com/jarfo/min-modulus/blob/2f3bff3069327b420a1abff50858bcdc2688636f/README.md#open-problem-4-all-finite-abelian-groups) is $2^{n-1}$ when the group can vary, attained in $(\mathbb Z/2\mathbb Z)^{n-1}$.

## Verification

**[Full Lean replay passed on 16 December 2026](https://github.com/nazeeh111/open-mathematics/actions/runs/49807719532).** The [workflow](https://github.com/nazeeh111/open-mathematics/blob/5c0a382888315285863e268316cbd443efd3cfed/.github/workflows/verify-29.yml) rebuilt all 284 modules of Renneson’s pinned release plus [Acceptance.lean](Acceptance.lean) and [FinalCheck.lean](FinalCheck.lean) with warnings treated as errors. The latter imports the local theorem and the release’s full results, including proofs using literal multisets. Lean replayed the entire import closure from an empty kernel environment. The [axiom report](axioms.txt) covers the three local statements and 30 release results. Every entry lists only `propext`, `Classical.choice` and `Quot.sound`.

As a negative test, the runner tried to use the same theorem to prove a strict inequality. Lean rejected it with a type mismatch. Equality already occurs for the two residues modulo two.

In a local replay, the release’s [two arithmetic checks](https://hexagonmath.org/pdf/2612.01482v1#page=39) agreed on all 56,929 rows for $6\le n\le99$. They verified 35,900 nonzero multipliers with exact arithmetic. These calculations check the finite inequalities. The Lean proof also derives the inequalities from validity and handles the other sizes.

[Renneson’s Lean theorem](https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/Fonollosa.lean#L60-L65) states leastness for arbitrary indexed labels. [Acceptance.lean](Acceptance.lean) applies its lower-bound direction to the [question as stated](../../RESEARCH_PLAN.md#m29). Distinctness gives $N\ge n\ge2$. Casting the natural counts to integers preserves their total and modular weighted sum. A second formulation specifies the logarithm by $2^r\le n<2^{r+1}$. A third checks the finite-set statement directly. [Prove2Me](https://prove2.me/theorems/67fbce28-44f4-45cb-8e37-de63df56557c) also records the unrestricted theorem as proved, using a port of Renneson’s development.

## Reproduction

Run from this directory with Git, elan and Python 3.11 or later installed. The release pins Lean 4.33.1 and Mathlib at [0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).

```sh
set -e
work=$(mktemp -d)
git clone --depth 1 --branch v1.0.0 https://github.com/sidequestbob/fonollosa-minimum-modulus.git "$work"
test "$(git -C "$work" rev-parse HEAD)" = e6ccf3cfecc7f4f59521d5d495be477a24771944
python3 -I -B "$work/checks/verify.py"
python3 -I -B "$work/audit/run.py" --compare
cp Acceptance.lean FinalCheck.lean "$work/lean/"
cp axioms.txt "$work/expected.txt"
cd "$work/lean"
lake exe cache get
python3 -I -B replay.py --target FinalCheck --out ../build --jobs 1 --threads 1 --fresh
python3 -I -B ../scripts/check_axioms.py < ../build/AllResults.log
cmp ../build/Acceptance.log ../build/FinalCheck.log
cat ../build/Acceptance.log ../build/AllResults.log > ../actual.txt
diff -u ../expected.txt ../actual.txt
```

The replay script uses a new output directory for the proof. It invokes `leanchecker -v --fresh FinalCheck` after compilation. The last command should produce no differences. The two arithmetic checks are independent of Lean and can be run separately.
