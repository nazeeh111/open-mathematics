# Shannon capacity of the seven-cycle

**Paused after a verified lower-bound improvement on 20 December 2026.** The exact capacity is open. The paper is an unrefereed preprint.

$$
3.258852129545237 < \Theta(C_7)
 \le \frac{7\cos(\pi/7)}{1+\cos(\pi/7)}
 < 3.317667207394095392733208298072381372.
$$

[Paper](https://github.com/nazeeh111/open-mathematics/blob/32e5ec867a157f9d932a7429ad6bff51ccb698c6/problems/40-shannon-capacity-c7/matching/main.pdf) · [LaTeX and data](https://github.com/nazeeh111/open-mathematics/blob/32e5ec867a157f9d932a7429ad6bff51ccb698c6/problems/40-shannon-capacity-c7/matching/arxiv.tar.gz) · [Independent checker](https://github.com/nazeeh111/open-mathematics/blob/32e5ec867a157f9d932a7429ad6bff51ccb698c6/problems/40-shannon-capacity-c7/audit/four_phases.py) · [Prior work](https://github.com/nazeeh111/open-mathematics/blob/32e5ec867a157f9d932a7429ad6bff51ccb698c6/problems/40-shannon-capacity-c7/NOTICE.md)

## What the paper proves

Theorem 15.1 of *Matching first and second marks in codes for the seven-cycle* uses a choice among four phases shared by the two sides of a copy. It keeps the local codes and menus of [Theorem 13.1](https://github.com/nazeeh111/open-mathematics/tree/c77fcd9045fcee6c5ab379d55e25e6e9910e1b6e/problems/40-shannon-capacity-c7/matching) and increases the rational threshold by $0.000000000000324$. Sections 3 and 4 prove separation and count the assignments by exposing the two marks at different times. A fixed schedule accepts enough assignments. Equations (7) and (13) specify the length $d$ with $t=3.258852129545237$ and $M=\lfloor t^d\rfloor+1$. At the first different partial word, two specified letters in a common position separate. No continuation changes those letters.

The comparisons use $M^e>K^d$ against the size $K$ at each earlier dimension $e$. The 23 exact counts include [Zach Sparks’s December 7 certificate](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/1445683bc145445cfd1bcb7753782479565e2a9e/updates/2026-12-07) in 700 coordinates. The [successor](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/708730d9ba17032513c8e515c315d2201c7fe967/updates/2026-12-07) has the same numerical witness. The strongest separate construction replayed was [Rethna Pulikkoonattu’s second matching certificate](https://github.com/geekymode/shannon_capacity_graph_c7/tree/9bcb02390c2ca937592cdd9e6fb9f618d8f09c8c/matching-coupled-9a). Its threshold is $3.25885212577686563$, a difference of $0.00000000376837137$. For earlier witnesses of size $\lfloor r^e\rfloor+1$, the positive gap satisfies $t^e-r^e\ge 100\cdot3^{99}(t-r)>1$ when $e\ge100$ and $r$ is one of the earlier thresholds under comparison. Sections 12, 15 and 17 specify the finite comparisons. The theorem raises a capacity lower bound. It does not find the maximum at a given finite power.

Theorem 14.1 and Proposition 14.2 give a reduction to at most 89 complete tables and a price formula for the asymptotic test on the fixed local data. In Section 16, the unconditioned instruction law used here needs exactly $4^m$ product components to reproduce the support of $m$ independent copies. The rate with vanishing total variation error is strictly between $1.954491835$ and $1.954491838$ bits per copy. These conclusions concern different questions. A change of tables can change the law and the finite length.

## Verification and limits

From the extracted `anc` directory, run the following commands with Python 3.11 or later and unused paths for the two output tables. No search is required.

```sh
mkdir -p .work
python3 -IB matching/partition.py --mixture --derive
python3 -IB audit/multiplicity.py --mixture --rows .work/polynomial.json
python3 -IB audit/partition.py --mixture --checkpoint .work/mixture.state --rows .work/literal.json
cmp .work/polynomial.json .work/literal.json
python3 -IB audit/four_phases.py --rows .work/literal.json
python3 -IB audit/phase_cost.py
```

The direct traversal visited 39,837,111 alternatives. The retained table has 800 masses and 70,400 weighted demand entries. Its 16,326,944 bytes have SHA-256 `215bdb2802822f27422eeed4b717ba7a159d56d3f641ba763b5be1c52cca7548`. The minimum floor of $10^{35}$ times the excess in (19) is $116749991390117148889256$. Both calculations of $d$ give $350343799$ modulo $1000000007$ and $741739541$ modulo $1000000009$.

For that table, Lean 4 checks 915 closed arithmetic statements with no axiom dependencies. It also verifies the four-phase counting rule and 25 further statements through the prescribed length. These additional checks use at most the standard principles `propext`, `Quot.sound` and `Classical.choice`. The last implication assumes the physical refinement, comparison and routing rules and the count of assignments. These are established in the written proof and executable checks. The [unconditional Lean result](https://github.com/nazeeh111/open-mathematics/tree/876a1cd9646f06bdd9d4d48c38a5d177f0a0bed9/problems/40-shannon-capacity-c7/lean) gives $\Theta(C_7)>3.258844060341716166798882686746053264$ and the classical upper comparison.

Two obstacles remain. Allowing offers from both sides can change which positions are present before the first comparison. Balance alone does not give the alignment in Lemma 3.1. Also the entropy and phase results restrict a particular construction. Improving [Lovász’s bound](https://doi.org/10.1109/TIT.1979.1055985) requires an upper estimate valid across all powers. The remaining interval has width less than $0.058815077848858392733208298072381372$.

Nazeeh Abdul-Hadi’s paper builds on Mira’s marked codes and Pulikkoonattu’s product refinement. The paper and notices credit the earlier code and certificate authors. OpenAI Codex assisted with the mathematics, implementation, checks and writing. A separate Codex review reconstructed the physical comparisons, retained table, finite estimates and phase bounds. It used the previous finite witness for the cross-power comparison. External peer review remains outstanding.
