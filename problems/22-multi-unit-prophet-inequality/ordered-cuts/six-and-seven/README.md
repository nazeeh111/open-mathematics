# Five, six, and seven draws with two selections

The exact ordered-cut game gives the following certified bounds.

| Draws | Lower bound | Strict upper bound |
| --- | ---: | ---: |
| 5 | 0.891845 | 0.891851 |
| 6 | 0.882855907 | 0.8828582 |
| 7 | 0.876084159 | 0.876090 |

The intervals prove strict decreases from five draws to six and from six draws to seven. The latter comparison holds even though uniform rejection deletion can fail to transport a seven-draw guarantee back to six draws.

Run `python3 verify.py` in this directory. The [certificate data](certificates.json) store word probabilities for the lower bounds and mixture weights on comparator words and quantile layers for the upper bounds. All stored selection times are zero-based. The replay uses the Python standard library and the adjacent [ordered-cut separator](../separation.py).

For each lower bound, the verifier checks the slack over the full quantile interval for every comparator word. For each upper bound, it averages normalized cut payoffs using a fixed rational mixture of positive quantile layers and comparator words. Any strategy's worst cut payoff is at most this weighted average. The verifier maximizes the weighted average over all individual decision words, which also bounds it for any probability distribution on words. All comparisons use exact rational arithmetic.
