# A uniform comparison of long horizons

[Preprint](time.pdf) · [LaTeX](time.tex) · [Source archive](arxiv.tar.gz) · [Verification and contributions](review.md)

Let $v_{k,n}$ be the infimum over known nonnegative i.i.d. laws of finite positive mean of the best expected online reward divided by the expected top-$k$ sum. For every $1\le k\le n$ with $N=n+1\ge130000$ the result is

$$
v_{k,n}-v_{k,n+1}>
\frac{1}{500n}\sqrt{\frac{k}{N(N-k)}}.
$$

The same estimate holds with an independent random seed. The law may vary with the horizon. The proof prices a power of the odds of selection and accounts for increases in a time derivative. These steps allow a common comparison for infinitely many rejection budgets.

The [Lean statement](anc/Check.lean) uses the original probability spaces. Together with earlier formal comparisons, the theorem gives an equivalence between ORdős 58 and a finite set of 383,369,970 pairs, specified in Corollary 7.1. The [all-horizon mathematical proof](../monotonicity/) includes these pairs. Its two general deletion-cost calculations have separate integer replays outside Lean.

## Reproduction

Run in this directory with Python 3 and its standard library.

```sh
python3 -I -B anc/check.py
python3 -I -B anc/independent.py
python3 -I -B anc/opposite.py
python3 -I -B anc/encode.py ../monotonicity/lean/Prophet58
python3 -I -B audit/direct.py
```

The [results](verified/) include both arithmetic replays, the test of a faulty interpolation rule, the comparison with the Lean inputs and the application reports. The arithmetic checks use the [same knots](anc/data/) and different calculations of the quadratic remainders.

Extract [the archive](arxiv.tar.gz) into an empty directory. For the formal verification, use Lean 4.19.0, Lake and the pinned Mathlib dependencies. The archive contains the 521 local modules required by the proof. The kernel checks on long integers take substantially longer than the two Python calculations.

```sh
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error time.tex
done
sh anc/verify.sh
```

In the repository, run `python3 -I -B audit/package.py /tmp/time.tar.gz` to regenerate the source archive against the [pinned inventory](audit/lean.sha256).
