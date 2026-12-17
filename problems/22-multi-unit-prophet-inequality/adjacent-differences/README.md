# Adjacent differences for two choices

[Paper](differences.pdf) · [LaTeX](differences.tex) · [Self-contained source archive](arxiv.tar.gz) · [Verification record](review.md)

For a known nonnegative i.i.d. law of finite positive mean, compare the optimal online expected sum of two selections with the expected sum of the two largest observations. Let $v_{2,n}$ be the infimum of that ratio at horizon $n$, put $\beta_2=\lim_n v_{2,n}$ and write $b_n=n(n+1)(v_{2,n}-v_{2,n+1})$. We obtain

$$
\lim_n b_n=\lim_n n(v_{2,n}-\beta_2)=\frac{1-\beta_2}{P_2}\in(0.269,0.276), \qquad
0.8371400888\le\beta_2<0.8371400896.
$$

Here $P_2$ is the limiting prophet reward per observation for the compact optimizers of mean one. Theorem 3.1 gives a sufficient condition at any fixed capacity. The proof verifies it for two choices by analyzing the relative speeds of two marginal prices. Keeping the old rescaled law at the neighboring horizon incurs a positive error of order $n^{-2}$. The proof calculates the leading error and recovers it by changing the law.

The [all-horizon sign](../two-choice-kernel/) has a separate proof in Lean 4. The normalized differences satisfy $b_5<b_6>b_7>b_8<b_9$ and $b_8<\lim_n b_n<b_6$. [Proposition 8.1](differences.pdf#page=20) and the [direct formal statements](anc/Check.lean) bound each of the infima at horizons 5 through 10 on both sides.

## Reproduction

From this directory, Python 3 with its standard library suffices for the arithmetic.

```sh
python3 -I -B anc/verify.py
python3 -I -B audit/integrals.py
python3 -I -B anc/finite.py
python3 -I -B anc/finite.py ../two-choice-kernel/anc/inputs.txt
python3 -I -B audit/fractional.py
python3 -I -B audit/direct.py
```

The [trial data](anc/trial.txt) are inputs to the proof. A [numerical proposal program](audit/propose.cpp) illustrates their construction. The first two commands check the enclosures by different methods. The third checks the local extrema. The fourth repeats the chord calculation from the full table for 251 horizons. The last two test a random-horizon interpolation and the integrity of the Lean application. [Recorded outputs](verified/)

In a fresh extraction of the [archive](arxiv.tar.gz), run the following commands. The formal step uses Lean 4.19.0, Lake and the dependencies pinned in the manifest. The typesetting step needs only the source and a standard TeX installation.

```sh
sh anc/verify.sh
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error differences.tex
done
```

To regenerate the archive from this checkout, run `python3 -I -B audit/package.py /tmp/differences.tar.gz` and compare the result with `arxiv.tar.gz`.
