# Independent two-sided length136 engine

Bounded scope: reciprocal even-weight P dividing J136, degree1..66; enumerate every normalized a with a+a*=P, a0=1, using the existing decimal binary-reflected Gray seed convention. Filter gcd(a,P)=1 by the three irreducible atoms 3,139,1d7. This engine is intended to cover the remaining short-factor classes, including65/66. It is not itself a complete length136 result until a complete factor/shard manifest and all exit records are audited.

For each fixed s=aQ, Q=J136/P, parameterize g+g*=Q with g0=1 and its opposite endpoint0. Every internal mirrored pair contributes one independent bit; when the padded degree of g is even the center contributes one bit. Require ga*=0 at every occupied s position and ga=0 at every unoccupied s position. These are ordinary product coefficient equations, at both ends in alternating order0,135,1,134,…,67,68. The matrix uses reversed/shifted polynomial coefficient windows, with lowest-index pivots. This is algebraically distinct from the original full-lag autocorrelation equations in short_factors.cpp. It also differs from a one-sided packed elimination: both halves are explicitly enforced, and no implication from one half is assumed.

Since a+a*=P and g+g*=Q, these disjoint product equations are exactly the four-mask tiling condition. Materialize every affine solution t=gP. Apply the same independently available regular/period8 selector descent filters at s and t; emit only survivors. Diagnostic `--emit-all` additionally emits every partition before second-selector descent, with record prefix `partition`. Output survivor schema is `pair P_hex seed_decimal S_hex T_hex`, bit0 least significant. The ordered S,T convention agrees with short_factors.cpp; sorting records removes affine basis-order differences. Summary fields match the old full-lag format: degree P begin end enumerated nonprimitive first_descent inconsistent feasible partitions second_descent pending seconds. Intervals are half-open. No sign claim is made.

## Build and controls

```sh
clang++ -O3 -std=c++17 two_sided.cpp -o two_sided
clang++ -O3 -std=c++17 short_factors.cpp -o short_factors
clang++ -O1 -g -fsanitize=undefined,address -std=c++17 two_sided.cpp -o two_sided-sanitize
python3 two_sided_test.py
```

The regression checks all selected-factor end-boundary128-seed shards at degrees9,10,33,34,49,50,57,58,65,66 with ASan/UBSan. For degrees≤62 it compares canonical ordered survivors with the full-lag engine. Every emitted survivor also receives a separate Python mirror and every-lag parity check. The P=34b degree9 complete16-seed control has4610 identical ordered survivors. Beginning4096-seed controls at degrees33,49,57 also matched full-lag output. The frozen packed engine degree65/66 first4096-seed summaries agree in every counter, and all94/120 descending partitions were directly checked at every lag. A nonempty degree58 shard P=4b9d4aa52a95ce9, [2040,2056), emits exactly the same ordered survivor in all three engines. Nonempty degree-65 and degree-66 controls matched the frozen production binary on one and two ordered survivors respectively, including every counter. [Control details](review.md)

The bound audit uses192-bit containers for length136 products and128-bit parsing of degree≤66 P. Variable rows have at most67 bits and pivot arrays68 slots. All polynomial reversals use padded width136. Shift offsets lie within0..136 and avoid word-width shifts; the even center row is explicitly corrected because its two mirrored contributions coincide. Gray seed range is at most2^33. Every representative high-boundary shard was exercised under both sanitizers.

## Measured feasibility, not full execution

`two_sided.bench.json` pins the final source SHA and six bounded262144-seed benchmarks. Final nontrivial representative d49,57,65,66 cases ran at approximately128000–198000 seeds/second under current shared machine load. The d65 representative took1.33seconds and d66 took1.35seconds. This suggests roughly6.0wall-hours per full2^32-seed degree65 factor and12.3hours per full2^33 degree66 factor at that rate. Some contiguous even-degree ranges are entirely nonprimitive and process far faster; their rate must not be used for optimistic whole-run estimates.

The remaining scope supplied by the theory worker is [(P,Q) in even_factors.splits(136) with57≤degree(P)≤67 and audit_short.v1(Q) in(3,5,6), excluding P=33333333333333333 and55555555555555555]. This gives40 factors, eight each at degrees57,58,60,65,66, and118111600640 total seeds. At representative rates128000–198000 this is roughly166–256process-hours before nonprimitive-block savings. A complete run requires review of that manifest and capacity estimate.

The six benchmark logs total less than1KB, with only one emitted pending-sign pair, but survivor density depends on factor/seed range: the tiny d9 control emits4610 records. Therefore full-run disk estimates need actual remaining-factor survivor counts or conservative output monitoring. Benchmarking and regression only were run; no full large job was launched, and no commit was made.
