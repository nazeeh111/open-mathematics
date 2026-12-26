# Stability against a bound on every channel

Work in the problem directory, or in `anc/` after extracting the source archive. The proof and recovery checks require Python 3.11+ and only the standard library. NumPy and SciPy are used to propose designs. The optional derivative test runs if they are installed.

For real rows $a_i$ define $\tau=\min_{|B|=m,\ \|x\|_2=1}\|A_Bx\|_\infty$. At $2m-1$ rows, $\tau$ is the exact lower Lipschitz constant for amplitudes measured in the maximum norm. It is also the smallest maximum Euclidean row perturbation that breaks injectivity. These are deterministic error bounds. They do not describe the distribution of sensor errors.

## Verify the mathematical results

```sh
python3 -B -O radius/criterion.py
python3 -B -O radius/compare.py
python3 -B -O radius/five.py
python3 -B -O radius/midpoint.py
python3 -B -O -m unittest discover -s radius
```

* `criterion.py` checks all eleven classes for $m=4$. It verifies the isolated roots, active and inactive corners, signed Plücker multipliers, strict quadratic forms and all 908 normalized determinant sign lists. The proof uses one integer file per class in `certificates/`. The class 6 optimum is strictly between 0.094862714353181996 and 0.094862714353181997.
* `compare.py` tests the previous Euclidean optimizer and the rounded direction file. It checks both complete enumeration and the reduced list of eleven corners. The exact optimizer uses the isolated root. The unit sensors in `unit-direction.json` normalize the individual integer rows. Their uniform score lies in $[0.094862714353180,0.094862714353181)$.
* `five.py` proves all 2,016 inequalities on $0<t\le10^{-6}$ with polynomial coefficients in $\mathbb Z[\sqrt 3]$. This verifies the dimension-five obstruction independently of the limiting argument.
* `midpoint.py` checks a pair of signals for the rounded rank-four frame. The rational decoder incurs exactly the guaranteed error on each, about 0.32942. Neither signal was used by the decoder. The verifier reconstructs the pair to check the example.

## Evaluate and optimize another design

For nonzero integer directions `rows`, supply a JSON object with `"format": "bw-direction-v1"` or `"format": "integer-directions"`. Each physical row is the given row divided by its Euclidean length.

```sh
python3 -B -O radius/channels.py --digits 15 radius/unit-direction.json
python3 -B -O radius/channels.py --all-signs --digits 15 radius/unit-direction.json
python3 -B -O radius/check_channel.py radius/refined/m*.json
python3 -B -O radius/verify_refined.py 5 6
```

`channels.py` accepts any row count greater than the column count. It computes determinant signs with integers, rejects singular blocks and uses the row exchange theorem to reduce the list of candidates. The interval means `lo/den <= tau < hi/den`. The witness is the block and corner for the upper bound. For small cases `--all-signs` skips the sign reduction.

`check_channel.py` verifies a stored `channel` field with an independent algorithm. It needs only the endpoints, witness, signs and row directions. It bounds the two scores for rational arrays with slightly weakened and strengthened rows. It checks the lower bound by a one-sided Schur recursion, then rational inverse tests and full corner enumeration when needed. No sign criterion is assumed.

`verify_refined.py` without arguments covers dimensions 5 to 10. This longer replay verifies both channel scores and the Euclidean bracket after refinement. Original directions are stored under `search.start_rows`. In the repository they are also compared to the earlier design. The source paths and channel certificates are in `sources.json`. It also checks that the determinant signs match up to global reversal, counts the candidate corners and requires an interval one unit wide in the last decimal place. The independent kernel for the lower Euclidean bound is in `design/certify.py`. The rank-ten channel gain is about 10.6%. The rank-nine change is below $10^{-9}$ in relative terms. These local results give no optimality or asymptotic conclusion.

For optimization, install the pinned numerical dependencies from `requirements.txt`. In the repository use, for example,

```sh
python3 -B -O radius/optimize.py certificates/frames/m5-refined.json .runs/refined-5.json
python3 -B -O radius/check_channel.py .runs/refined-5.json
python3 -B -O radius/fit.py --classes 6 --folder .runs/channel-roots
```

From an extracted archive the input for the first command can be generated with

```sh
python3 -B -c 'import json,pathlib; r=json.load(open("radius/refined/m5.json")); pathlib.Path(".runs").mkdir(exist_ok=True); f=open(".runs/start-5.json","x"); json.dump(dict(format="integer-directions",rows=r["search"]["start_rows"]),f); f.close()'
```

Use `.runs/start-5.json` as the input. Run the first command separately for each start, with the recorded budget and a separate output file. Re-running a command with an existing output verifies its scores and checks the settings. If no strict improvement is certified, the optimizer reports failure and does not export a new design. Different solver versions can propose different directions. The [recorded search output](refinement.txt) preserves the original output paths and the passes for these six proposals. SLSQP status 9 means an iteration limit. Dimensions eight and ten finished with that status, and the first pass in dimension nine did too. No convergence claim enters the bounds. With `fit.py` omit `--classes` to run every sign class. Each completed class is checked and saved separately.

## Decode amplitude data without the noise level

```sh
python3 -B -O radius/decode.py radius/midpoint.json .runs/decoded.json
python3 -B -O radius/check_decode.py .runs/decoded.json
python3 -B -O radius/midpoint.py --write .runs/recreated.json
```

For other observations use three, five or seven rows. Give the decoder an object such as

```json
{
  "format": "bw-peak-observation-v1",
  "rows": [[1,0], [1,2], [1,-2]],
  "data": ["1/4", 20, 20]
}
```

If the integer row is $X_i$ and $q_i=\|X_i\|^2$, a rational number $b_i$ in `data` represents $b_i/\sqrt{q_i}$ in the unit-row model. Integers and rational strings are supported. Negative data are replaced by their magnitudes. The decoder also accepts the earlier `bw-observation-v1` and nested `bw-recovery-v1` formats. It computes its own bound for this noise model. The estimate is in ordinary signal coordinates and is meaningful up to overall sign.

For the reported squared bound $w^2$, reconstruction error is at most $\|e\|_\infty/w$ when $\|e\|_\infty<w\|x\|_2/2$. The rational sensor scaling gives $\tau/(1+10^{-12})\le w\le\tau$. The checker independently reconstructs every signed region by solving at contacts on $m+1$ rows. It verifies the lower bound itself, which patterns are retained and a common estimate for every required vertex ball. This proves a conditional guarantee for all admissible inputs at the datum. An unknown experimental error is not verified by the certificate. The implementation is exponential and intended for the small dimensions supported.
