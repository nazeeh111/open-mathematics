# Q. Can a second physical system absorb the finite-size error?

The 50 calculations in O are visible. In that study the centered doubling slopes at the largest size, with cap 128, exceeded the proposed powers by about 0.017 for all five loop weights. The effect was less uniform at smaller sizes, and some changes with cap exceeded the spread between parameters. This new test concerns an empirical correction suggested by those data. It is distinct from a first-principles prediction and could fail in the higher-accuracy run.

Fix two previously unused sizes for the observable of O, k=20 and k=40. Define C(k,n) as the average of U at j=k−1 and k. For n=2 only, solve for the whole profile at caps 128 and 192. These are the reference data. For new weights n=2 cos(3π/7), √2 and 2 cos(π/7), the proposed continuum powers β are 13/7, 3/2 and 9/7 respectively. Before computing the new targets save the following four forecasts for C(40,n)/C(20,n). Here w is the ratio of the mean killed triangular Green entries and u the ratio of the reference means C(k,2) at matching cap.

1. The leading continuum expression 2^(−β).
2. The walk prediction w^β.
3. The shifted walk prediction w · 2^(1−β).
4. The shifted loop prediction u · 2^(1−β).

Also save two 40-box predictions for the spatial profile normalized by the mean of positions 39 and 40. Use either the walk entries raised to β or the measured n=2 entries raised to β and divide by the same prediction's central average. Score on 1/4 ≤ j/79 ≤ 3/4. Compare root mean squares and maximum relative errors. This normalization uses one average of the target in scoring only. Check signs, imaginary parts and sensitivity to the two caps. No target receives its own fitted scale adjustment.

Prediction for the cap-192 comparisons. The fourth forecast will beat the first three on mean absolute log-base-two error and have maximum such error below 0.004 across the three weights. For normalized profiles I expect the reference loop forecast to have lower mean RMS error than the Green forecast. Failure to beat compression sensitivity is informative. Retain all outcomes. These are new tests of finite ratios for a lattice observable, with no claim that a lattice theorem follows from the continuum proof.

Record the protocol and list of jobs before computing the references. Freeze the reference data and predictions before computing the three new weight profiles. Use the same signed tensors and normalizations as O. Use separate files for this test.
