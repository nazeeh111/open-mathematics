# The 17-to-18 draw comparison for capacities three through eight

The exact replay proves \(\operatorname{val}(k,18)<\operatorname{val}(k,17)\) for these six capacities.

| Capacity \(k\) | Lower bound at 17 draws | Upper bound at 18 draws | Gap lower bound |
| ---: | ---: | ---: | ---: |
| 3 | 0.8908771577 | 0.8906241037 | 0.0002530540 |
| 4 | 0.9130331151 | 0.9124544407 | 0.0005786745 |
| 5 | 0.9277998313 | 0.9271515488 | 0.0006482825 |
| 6 | 0.9386639618 | 0.9379415044 | 0.0007224574 |
| 7 | 0.9471821524 | 0.9464107503 | 0.0007714022 |
| 8 | 0.9542372311 | 0.9533991035 | 0.0008381276 |

Run the standard-library replay in this directory with

    python3 verify.py

The [stored rational witnesses](../../../../ordered-cuts/finite-search/triangle/certificates.json.gz) already contain the six 17-draw records. At 17 draws the replay uses their primal rectangles and verifies the ordered-cut payoff across the full continuous quantile range via the existing [finite-search verifier](../../../../ordered-cuts/finite-search/README.md).

For the 18-draw upper bound, aggregate the stored dual weights by quantile. For a quantile \(q\) with aggregate normalized weight \(w_q\), assign the reward-layer width \(w_q/B_{17,k}(q)\). The increasing quantile sequence gives the masses by successive differences, with the probability after the final layer at zero. These widths and masses define an ordinary finite rational law. The replay computes its optimal 18-draw online reward by Bellman recursion and its prophet reward by integrating the capped binomial count over the layers. The construction only uses that the dual weights are positive and sum to one. The resulting ratio bounds the worst-case value from above even if the 17-draw dual certificate has slack.
