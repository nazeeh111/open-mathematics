# Strict horizon monotonicity for the three-choice i.i.d. prophet inequality

[Preprint](three.pdf) · [LaTeX](three.tex) · [Self-contained arXiv package](arxiv.tar.gz) · [Verification record](review.md) · [Lean components](lean/) · [Problem status](../status.md)

Write $r_n$ for the infimum, over known i.i.d. nonnegative laws of finite positive mean, of the optimal online reward with three choices divided by the expected sum of the largest three draws. Theorem 1.1 proves

$$
r_{N-1}-r_N\ge \frac{1}{200N^2}\qquad (N\ge 4).
$$

It follows that $r_\infty=\lim r_n=\inf_{n\ge3}r_n\ge0.87392$ and $r_n-r_\infty\ge 1/(200(n+1))$. This answers the three-choice case of the question about the infimum over horizons in [Jiang, Ma and Zhang, §1.2](https://arxiv.org/pdf/2205.00588v5#page=6). It leaves the unrestricted ORdős comparison open here.

## Two parts of the proof

* **Longer horizon at least 9,000.** Take a longer policy covering all quantile layers. Simulate one rejection without using a draw. A change of variable cancels the leading random jump in the probability of still needing the skip. A piecewise linear bound controls the cost of a skip left until the end, uniformly over every sufficiently small step size, including steps crossing a mesh point. The [upper calculation](upper.cpp) works with integers. A [separate lower calculation](lower.py) certifies a coverage policy and a reward integral.
* **Longer horizon from 4 through 9,000.** The [integer verifier](proof.hpp) checks a policy for all laws and a compact upper witness approximable by ordinary laws. The [join](combine.py) compares the shorter lower bound with the longer upper bound, starting with $r_3=1$. The last pair also belongs to the analytic range.

An [exact test](falsify.py) shows why carrying each layer to a longer horizon while preserving its expected overflow is insufficient. For three choices, this prescribed transformation raises the ratio of one law from 32 to 33 draws. The optimized ratios go in the other direction.

## Reproduction

Use Python 3 with assertions enabled and a C++17 compiler supporting signed and unsigned 128-bit integers. The Python programs use the standard library. Run from this directory.

```sh
sh all.sh
```

The script retains results in a fresh local directory. For individual checks, use the following commands. The last two searches regenerate all witnesses and are the expensive step.

```sh
python3 -I -B lower.py
python3 -I -B falsify.py
c++ -std=c++17 -O3 upper.cpp -o upper
./upper h.txt 9000 50 30
c++ -std=c++17 -O3 search.cpp -o search
c++ -std=c++17 -O3 fast.cpp -o fast
./search seed.txt 4 5200 .08 > first.txt
./fast seed.txt 5200 9000 .08 > second.txt
python3 -I -B combine.py --write bounds.txt first.txt second.txt
```

Check the exit status of each command. Every block must succeed. An interval can be divided into inclusive subintervals with shared endpoints. Run each subinterval using the indicated search program and give all result files to the same join command. The floating point search can produce slightly different valid witnesses. Only the integer inequalities determine acceptance. The [saved bounds](bounds.txt) provide reference output, which requires regeneration from the witnesses to verify the bounds on the infima.

For an independent audit of the table and selected witnesses use `sh audit/replay.sh` with Clang's undefined behavior sanitizer available. See [review.md](review.md) for the inputs and scope of each check.

Nazeeh Abdul-Hadi selected the problem, specified the model and directed verification and publication. OpenAI Codex developed the argument, numerical witnesses, verification programs, Lean components and manuscript. These are internal checks.
