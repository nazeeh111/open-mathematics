# Lean replay of the Bernoulli smoothing derivative

[Smoothing.lean](Smoothing.lean) proves the derivative formula used in the [large-capacity bridge](../bridge/README.md). The theorem `capped_smoothing_derivative` has arbitrary natural cap r and t = n + 1 original equal probabilities. A recursive binomial expectation handles the first t coordinates and the expression `testAlong` accounts for the extra coordinate. The proof differentiates the expectation of a general test function and reduces the second difference of the capped count to minus the indicator of exactly r − 1 hits. The resulting factor is −λ²(1 − s)/(t(t + 1)), where λ is the fixed count intensity.

The formalization covers the polynomial derivative at every real s. The pointwise bound on the central probability, integration, and comparison with the hard law are supplied in the bridge argument.

Replay in zsh from the workspace root with Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`:

```zsh
paths=(.ym-formal-stage/clean-lake/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH=${(j.:.)paths}
.ym-formal-stage/toolchain/lean-4.19.0-darwin_aarch64/bin/lean \
  .prophet-58/problems/22-multi-unit-prophet-inequality/near-capacity/five-rejections/lean/Smoothing.lean
```
