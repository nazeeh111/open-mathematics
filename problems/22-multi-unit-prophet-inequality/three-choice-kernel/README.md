# A verified comparison of adjacent horizons for three i.i.d. prophet selections

[Paper](three.pdf) · [LaTeX](three.tex) · [arXiv source and standalone Lean project](arxiv.tar.gz) · [Verification record](review.md) · [All capacities](../monotonicity/)

Let $v_T$ be the infimum over known i.i.d. nonnegative laws of finite positive mean of the optimal online reward with three selections divided by the expected sum of the three largest observations. Each horizon has its own infimum. Let $\beta_3=\inf_{T\ge3}v_T$.

**Theorem 1.1.** For every integer $T\ge3$,

$$
 v_T-v_{T+1}>\frac{1}{100T(T-2)},\qquad
 v_T>\beta_3+\frac1{200}\left(\frac1{T-2}+\frac1{T-1}\right).
$$

The ratios decrease strictly to $\beta_3$. For $3\le T\le214$ the scaled gap $T(T-2)(v_T-v_{T+1})$ exceeds $1/8$. At $T=3$ it is less than $127/1000$. The [Lean statements](../monotonicity/lean/Prophet58/TrioComplete.lean) include the product experiment and allow arbitrary independent private randomization.

## How the proof covers all horizons

* For $3\le T\le214$, the [finite tables](anc/inputs.txt) bound each reciprocal infimum at horizons 4 through 215. At three draws the ratio is one. Each certificate combines incoming masses before testing the residual at the common forced line. A [second calculation](anc/envelope.py) discards the line corrections and minimizes over every raw affine function at each partition point.
* For $T\ge215$, a calibrated policy at $T+1$ draws gives a policy at $T$ draws. The [stopped moment](../monotonicity/lean/Prophet58/TripleMoment.lean) bounds the available gain. A [piecewise bilinear comparison](../monotonicity/lean/Prophet58/StripMove.lean) controls the cost of deleting one rejection. The step may cross a time knot and several spatial intervals. The proof covers real states between the nodes and the entire unbounded continuation.

The [earlier three-choice proof](../three-choice/) uses a different method and gives a smaller constant. The new proof is independent of its numerical bounds and of the general proof's output tables.

## Reproduce

From this directory, use Python 3.8 or newer. These commands use the standard library.

```sh
python3 -I -B anc/check.py
python3 -I -B anc/envelope.py
python3 -I -B anc/profile.py
python3 -I -B audit/vertices.py
python3 -I -B audit/challenge.py
python3 -I -B audit/transport.py
```

The first three scripts are in the submission archive. The [vertex audit](audit/vertices.py) reads the Lean declarations directly. The [control tests](audit/challenge.py) alter the certificates and compare with the earlier enclosures. The [law tests](audit/transport.py) check two stronger claims that fail in the original stochastic model.

For the standalone formal proof, extract [arxiv.tar.gz](arxiv.tar.gz) into an empty directory. In that directory run the following with Lean 4.19.0 and Lake. Mathlib and its dependencies are locked by revision in the included manifest.

```sh
sh anc/verify.sh
```

The two generators [finite_lean.py](anc/finite_lean.py) and [strip_lean.py](anc/strip_lean.py) reconstruct the data modules. The [application](anc/Check.lean) states the comparison directly in terms of measurable acceptance events. The [repository check](../monotonicity/lean/verify.sh) compares the generated declarations byte for byte with the committed sources.

To typeset the paper, run `pdflatex -no-shell-escape three.tex` three times in the extracted directory. To regenerate the archive from this repository, run `python3 -I -B audit/package.py /path/to/output.tar.gz` with a new output path. The numerical search is unnecessary for either proof replay.
