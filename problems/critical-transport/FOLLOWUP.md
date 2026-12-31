# Two tests of a change of scale

These predictions concern **ratios and scaling profiles**. The earlier [two-point study](FORECAST.md) concerned the probability of a particular polymer event.

## Can a Gaussian reference predict the drift in a loop measurement?

Take a honeycomb rectangle and put one probe in its first complete face at the left of the middle row. Move the second probe to the center. Measure the expected number of loops enclosing both and divide by the weight $n$ per closed loop. Call the central average $C(k,n)$, with $k$ specifying a $(4k-1)$ by $4k$ box. The [probe definition](notes/rim-protocol.md) fixes the coordinates.

At the largest previous size the exponents estimated by doubling the box all missed their nominal values by about 0.017. That observation suggested a correction. The new test uses the measured ratio in a reference ensemble with $n=2$. For three previously unmeasured weights and a new pair of sizes, predict

$$
\frac{C(40,n)}{C(20,n)}
  \approx 2^{1-\beta_n}\frac{C(40,2)}{C(20,2)},
\qquad \beta_n=1+\frac{2}{\pi}\arccos(n/2).
$$

The comparison uses two truncation levels. It includes simpler alternatives, predicted shapes and a sharp accuracy target. The leading power was suggested by continuum theory. The correction is an empirical hypothesis about finite networks.

[Scoring rules](notes/doubling-protocol.md) · [Reference measurements](results/doubling_base.jsonl) · [All predictions](results/doubling_forecasts.csv) · [Prediction code](src/doubling_predict.py)

## Can three children and six children give the same activation curve?

Put an irreversible activation rule on a tree. Each parent has one of two types and its children are more likely to have the same type. The probability of activation depends on the number of active children. The rules for three and six children differ. Both have a linear mode that exactly reproduces itself at criticality.

An exact calculation from their local probability tables predicts a fourth-root law. At criticality the root activation probability after $N$ steps, multiplied by $N^{1/4}$, should approach **0.628716715** in both models. Nine choices of control parameters test an entire crossover curve, including away from the critical point. A further change in just two local terms predicts a jump at **0.9997559194**.

[Scoring rules](notes/flow-protocol.md) · [Local tables and reduced equations](results/flow_laws.json) · [Scaling predictions](results/flow_forecasts.csv) · [Reduction code](src/flow_discover.py)

## Read and check the files

In the loop table the four size predictions repeat across positions `j`. The last two columns are the profile predictions at that position. In the activation table `u4` equals four times the detuning $u$, and `lower` and `upper` are integer numerators with common denominator `den`. A bracket bounds a limiting prediction. It gives no finite-depth error bar.

```sh
shasum -a 256 -c results/doubling_plan.sha256 results/doubling.sha256 results/flow.sha256
python3 -B src/flow_discover.py
python3 -B src/flow_predict.py
python3 -B src/doubling_predict.py
```

Run from this folder. The first computation uses only standard Python. The other two require SciPy and NumPy. The original forecasts remain in `results/`. Public commits let readers compare the recorded forecasts with later calculations.
