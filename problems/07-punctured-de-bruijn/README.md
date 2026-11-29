# Golomb’s punctured de Bruijn conjecture · partial results

**The general implication remains unresolved in this investigation.** The implication holds for orders one through ten using the cited classifications and finite checks. At order ten we recover exactly 60 qualifying cycles up to rotation, all m-sequences. At order eleven, any counterexample must have binary linear complexity at least 77. These are finite results. For arbitrary order we also give restrictions on complexity, distance from an m-sequence, and possible counterexample families.

## Statement and literature status

Write $N=2^n-1$, with $n\ge 1$. Read positions modulo $N$. Each nonzero binary $n$-word must occur once, exhausting the $N$ windows. The ideal correlation condition is
$$
\sum_{i=0}^{N-1}(-1)^{s_i+s_{i+t}}=-1\qquad(0<t<N).
$$
The question is whether there are coefficients $c_0,\ldots,c_{n-1}\in\mathbb F_2$ with $s_{i+n}=\sum_{j=0}^{n-1}c_js_{i+j}$ for every $i$. With the window hypothesis this register visits every nonzero state. When $n=1$, the word is $1$, there are no nonzero lags, and $s_{i+1}=s_i$. Cyclic rotation preserves all the conditions. Unit decimation preserves correlation but the window condition must be checked again.

On November 29, 2026 we checked the source’s Section 7, Golomb’s original classification problem, and later work under “span-n”, “modified de Bruijn”, “two-level autocorrelation”, “punctured de Bruijn”, and “cyclic Hadamard difference sets”. We found no published general resolution. Section 7 describes the implication as conjectural and its Theorem 7.19 rules out a particular family of lifts. Dreier and Smith checked every decimation at order nine. The published order-ten classification counts difference sets up to affine equivalence. Our order-ten checker uses that count and explicitly tests the individual decimations. [Section 7, definitions 7.15–7.16](https://doi.org/10.1007/s10623-026-01841-x) · [Golomb’s 1980 paper](https://doi.org/10.1109/TIT.1980.1056265) · [Dreier and Smith, §3](https://digitalvampire.org/diffset.pdf) · [Gaal and Golomb](https://doi.org/10.1090/S0025-5718-00-01196-0).

## What the checks establish

| Scope | Result and reproducible evidence |
|---|---|
| Orders 1–9 | Direct enumeration through order seven, four verified affine classes covering order eight by Cheng’s classification, and Dreier–Smith’s published proof at order nine. [Small-order checks and sources](orders1to9/) |
| Order 10, every candidate | Ten explicit affine classes exhaust the published class count. Of 600 distinct normalized decimations, 60 cover all nonzero windows. Every one passes the feedback equation on all 1,023 states. [Argument, Python, output](order10/) |
| Order 11, low linear complexity | An ideal cycle can be normalized to a sum of traces, each contributing 11 to its complexity. The number of terms is odd. Enumerating 48,294,436 supports through five terms yields eight nonlinear ideal supports in the search normalization. All fail the window test under every unit decimation. The first remaining complexity is 77. [Reduction, C++, output](sparse11/) |
| Arbitrary order, complexity | Span alone forces a nonlinear candidate to have complexity greater than $n+\lfloor n/2\rfloor$, and at least $2n$ for prime-power $n$. The proof factors the window polynomial by phases of the complementary recurrence. A separate Gauss-period argument uses balance and autocorrelation. [Proofs and related literature](theory.md) |
| Arbitrary order, Hamming distance | A distinct ideal sequence of the required weight differs from any given m-sequence in at least $(\sqrt3-1)2^{n/2}/2$ positions. The proof bounds the same correlation identity by a Kloosterman sum and by counts of pairs of changed positions. [Proof](distance.md) |
| Number-theoretic families | Reflection excludes every weight-compatible Paley decimation at Mersenne prime periods for $n\ge5$. The Ramanujan–Nagell theorem reduces the prime-period Hall sextic family to three periods, and exact tests leave only order-five m-sequences. [Paley argument](paley.md) · [Hall argument and checker](hall/) |
| GMW and Welch–Gong, through order 20 | Across the specified formulas, 1,014,963 GMW and 63,014 Welch–Gong cases were checked after symmetry reductions. The only passes were order-five m-sequences. A projective rank criterion explains how to detect collisions in the GMW family. [Definitions, proof, C++, output](families/) |
| Formal verification | Lean 4.19.0 expresses the unrestricted implication and proves the implication for orders 1–3, the all-order correlation–distance equivalence, and the combinatorial reflection step used to exclude Paley words. The computational searches and general exclusions above have separate verification scopes. [Lean statements, exact scope, and replay](lean/) |

## What remains

At order eleven one can also bound the other end of the remaining range. Use the [normalized trace expansion](sparse11/) and let $c_e$ be its binary coefficient at exponent $e$. For every $z\in\mathbb F_{2048}^*$, the field sum $\sum_{x\ne0} f(x)f(zx)$ vanishes. It counts either 1024 ones at $z=1$ or 512 common ones at any other shift, both even. Expanding the product and summing powers of $x$ gives $\sum_e c_e c_{-e} z^{-e}=0$ for every $z$, hence every $c_ec_{-e}=0$ by uniqueness of interpolation on the multiplicative group. The 186 nonzero cosets pair off under negation: if $2^j e=-e$, the order of doubling modulo $2047/\gcd(e,2047)$ would be even, whereas it divides 11. Thus at most 93 cosets occur. A counterexample here would have complexity $11t$ for an odd $t$ between 7 and 93 inclusive.

We have no argument that a general candidate falls below the complexity threshold or within the Hamming-distance exclusion. The known construction families also lack an exhaustiveness theorem in general. At order eleven the unrestricted search already involves 186 nonzero doubling cosets. Pushing the enumerator one odd support size further would establish another finite bound. A general resolution needs a structural restriction using the full window and correlation hypotheses together, or a specific higher-complexity cycle satisfying both that fails every linear feedback rule. The published search for period 2047 also distinguishes its partial enumeration from an exhaustive classification. [Period-2047 search, pp. 12–18](https://coding.yonsei.ac.kr/publications/domestic_conference/pdf/domestic_conf_47.pdf).

The [independent review record](review.md) identifies the reviewed artifacts and their dependencies.

**Contributions.** Nazeeh Abdul-Hadi selected the problem and its exact conventions, directed the investigation through his research framework, and specified the verification and reporting standards. OpenAI Codex performed the literature searches, developed the arguments and programs, ran the computations and Lean checks, and drafted the research record. The order-ten class count and the cited theorems are prior work. This repository records independently reproducible checks and partial arguments without claiming publication priority.
