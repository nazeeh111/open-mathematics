# Verification of the two-to-three rejection comparison

The [ORdős catalogue](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json) listed the full problem as open with zero submissions when rechecked on 2 December 2026. This result covers the finite comparison from $k+2$ to $k+3$ draws for every capacity. The unrestricted adjacent-horizon statement remains open here.

A reviewer in a separate Codex context reconstructed the short lower and long upper bounds, checked the Poisson layer integration and time-schedule comparison, and replayed all four rational certifiers. The reviewer also compared the compressed two-rejection word formula to direct rank counts on 4,907 pairs. The moderate-capacity verifier covers every integer from 70 through 9,999. The small verifier requires precisely the consecutive capacities from 2 through 69. The analytic inequality applies from 10,000 onward, and the previous single-choice proof covers capacity one. These are internal AI checks; external mathematical review remains outstanding.

Run the following from this directory using Python 3 with assertions enabled:

~~~sh
python3 two-savings/verify.py
python3 upper-instance/verify.py
python3 small/verify.py
python3 moderate/verify.py
tectonic diagonal.tex
~~~

The [Lean replay](lean/README.md) checks integer arithmetic for the four-tier law. A shorter 512-step coarse calculation together with the written common-refinement and Poisson arguments gives a gap above $0.22$ at the large-horizon cutoff; this also suffices for the theorem. The Python calculation proves the sharper $0.222$ bound. The stochastic model, analytic transfer and all-capacity chaining are written proofs. An end-to-end Lean proof of Problem 58 remains open.

The primary review packet is `7d71342be64e1e22a46dd375ea11a0428aef4969db178eae05f31a8b95f45310`. The integrated manuscript and supporting results were reviewed in packet `47aca584f169ec05f311716e1ec470c464edf9bab8c006faf77d62dbad00357a`. The reviewer independently compiled the Lean proof and requested that the manuscript distinguish the 512-step Lean bound from the 16,384-step Python bound. The final corrected packet is `d240ace08fba9f915e4624a470aa58ab4a6fe6d9c01c2178c1569f583618ec1c`. From the Problem 22 directory run `stack+ review verify ID --current` using the final ID. The packet chain includes the fixed-rejection limit, the manuscript, the finite data and the companion [support-size argument](../../extremal/support-size.md).

**Remaining mathematical question.** For fixed $r$, the [Poisson reduction](../fixed-rejections.md) relates the sign at high capacity to consecutive sharp additive regrets $\gamma_r,\gamma_{r+1}$. The two-to-three case has a certified strict separation. An ordering for arbitrary $r$ and a transfer covering all the corresponding finite horizons are still needed.
