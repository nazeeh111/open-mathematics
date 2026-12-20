# Two matching certificates of Rethna Pulikkoonattu

These two independent refinements of [Abdul-Hadi's earlier construction](https://github.com/nazeeh111/open-mathematics/tree/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching) use the [matching theorem](../matching/main.pdf) with 18 pools. Each has 46 groups of requests with two distinguished entries. The two thresholds below are strict lower bounds. The corresponding lengths come from (7) and (13) of the matching paper. They are not 700-coordinate counts.

| Original certificate | Threshold $r$ | Alternatives | Minimum floor of $10^{35}$ times the excess over one | Bits of $Z$ |
|---|---:|---:|---:|---:|
| [A higher threshold for the seven-cycle matching construction](https://github.com/geekymode/shannon_capacity_graph_c7/tree/8e9446aa274c273e123cf8eac1af0bf78192bd04/matching-9a) | 3.2588521256608499 | 5,851,822 | 107197470559239419888897 | 26,671 |
| [Two changed matching queries for the seven-cycle](https://github.com/geekymode/shannon_capacity_graph_c7/tree/9bcb02390c2ca937592cdd9e6fb9f618d8f09c8c/matching-coupled-9a) | 3.25885212577686563 | 5,851,852 | 104119154380185826751050 | 26,925 |

The first plan changes the nonprivate product codes in [the last plan of Theorem 10.3](../matching/offers-plan.json). In component `a2` replace 4092 and 15643 by 6494 and 15685, keeping the existing component available and naming the new one `local167`. Append 40 states to the product graph and redirect 18 outputs. Pulikkoonattu supplied this discrete change, the two sets of prices, the ordinary policies and the new queries in the second certificate. The second plan changes queries 35 and 43. Its query 43 also appears in [our rerouted plan](../matching/reroute-plan.json). The [later Lean supplement](https://github.com/geekymode/shannon_capacity_graph_c7/blob/04ffcb5954a734e57313e3f628134ed0a66ca43a/C7Lean/Seven/Result.lean) explicitly assumes the matching count.

## Replay

Run from the problem directory with Python 3.11 or later and a C11 compiler. The [driver](pulikkoonattu.py) reads four SHA-256-pinned JSON files. It executes only local code. Omit `--fetch` for subsequent offline runs or supply the four verified files in the same directory layout. Use a fresh directory to force a new reconstruction.

```sh
python3 -IBu audit/pulikkoonattu.py .work/pulikkoonattu --fetch
```

[Regeneration](../matching/bilateral.py) gave both original proof files byte for byte. A [separate geometry and arithmetic check](bilateral.py) reconstructed the products and physical comparisons. An [expansion by block](spread.py) counted the alternatives, signs and matching costs. We checked all 202 states, the 207 required comparisons of outputs, the 12,875,466 row comparisons on each side, the 36 type balances, the 295 gain inequalities and the finite losses. The minimum is at the empty signature in both plans. Each has 495,220 alternatives with repeated demand. The SHA-256 digests of the hexadecimal `total` string including `0x` are, in order,

```text
852989ef6f9793451bdcd4f49498f392a8b897d514ad6a6f371766eb7a2a3517
304f5c4858389be9fc4d103c780dc0707d41ee40c3dccdb901f13ab97543b4ac
```

The minimum excesses permit $\rho=1+10^{-12}$. For each total $Z$ take $N=10^{500}Z$ and the remaining parameters in Section 4.5. With $D_*=2100$ all size and loss estimates in the proof of Theorem 10.3 apply. The joint queries use the same two-slot rule with the checked local roles and reservations. The matching and continuation arguments give a code of size $K=\lfloor r^e\rfloor+1$ at the resulting $e$.

For comparison take $t=3.258852128230299$ and $M=\lfloor t^d\rfloor+1$ from Theorem 11.7. Here $t-r\ge0.00000000245343337$. Since $e\ge100$,
$t^e-r^e\ge100\cdot3^{99}(t-r)>1$. Thus $K<t^e$ and $M^e>K^d$. This compares the stated finite realizations. We make no optimality claim for either set of product codes.
