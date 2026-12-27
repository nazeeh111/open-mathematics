# Two slots, four or five draws

The [example in Section 2](../mesh.pdf) gives a compact test of the two quantifiers in [ORdős 58](https://ordos-problems.github.io/problems/kunit-prophet-iid-monotonicity-in-T.html). A universal policy bound goes on the short side. A single difficult distribution goes on the long side.

This supplement uses the same policy and distribution with slightly different tangents. It certifies

$$
v_{2,5}\le \frac{3\,850\,540}{4\,283\,449}<0.9<0.901\le v_{2,4}.
$$

So the worst-case guarantee drops by at least $8\,847\,549/4\,283\,449\,000$, or just over **0.206 percentage points**. We have bounds on the two separate infima. Neither fraction is claimed to give an exact infimum.

## Checking four draws

Follow [the four cutoffs](../README.md#a-four-draw-policy). At any chosen reward level let $x$ be the chance of exceeding it. The expected numbers above this level that the rule and the prophet take are

$$
\begin{aligned}
H(x) &= \min(1/2,x)+\tfrac12\min(3/20,x)+\tfrac12\min(5/8,x)\\
     &\qquad+\tfrac{59}{80}\min(5/16,x)+\tfrac{1129}{1280}x,\\
B(x) &= 4x-4x^3+2x^4.
\end{aligned}
$$

The two possible paths to one slot and one pass left have combined probability $59/80$. The expected number of offers taken after both passes are used is $1129/1280$. Thus one rule gives $H$ simultaneously at every level, even when the law has atoms.

The function $B$ is concave on $[0,1]$. On each interval below, use its tangent $L_t(x)=B(t)+(x-t)B'(t)$. The last two columns give $10\,000(H-0.901 L_t)$ at the endpoints, rounded down to integers.

| Interval | Tangency point $t$ | Left | Right |
| --- | --- | ---: | ---: |
| $[0,3/20]$ | $0$ | 0 | 23 |
| $[3/20,5/16]$ | $3/13$ | 21 | 26 |
| $[5/16,1/2]$ | $9/23$ | 8 | 11 |
| $[1/2,5/8]$ | $3/5$ | 58 | 200 |
| $[5/8,1]$ | $5/7$ | 30 | 659 |

Both $H$ and the tangent are affine on the interval. Nonnegative differences at both ends therefore prove $H\ge0.901 L_t\ge0.901 B$ throughout. Integrating over levels gives the same factor for expected totals, uniformly over all the laws. Lean uses the four Bellman inequalities to bound the optimum directly. The rule with randomized ties explains how to realize the guarantee. [Lean proof](Four/Lower.lean)

## Checking five draws

Draw independently from 20 equally likely entries with eight zeros, seven fives, four sevens and one 35. With $n$ draws and $k$ slots left, the best online reward is

$$
V_{k,n}=\mathbb E\max\{X+V_{k-1,n-1},V_{k,n-1}\},\qquad V_{0,n}=V_{k,0}=0 .
$$

This gives $V_{2,5}=1\,347\,689/80\,000$. The chances of exceeding levels from 0 to 5, 5 to 7 and 7 to 35 are $12/20$, $5/20$ and $1/20$. Writing $B_5(x)=2-2(1-x)^5-5x(1-x)^4$ gives

$$
P_{2,5}=5B_5(12/20)+2B_5(5/20)+28B_5(1/20)
=\frac{29\,984\,143}{1\,600\,000}.
$$

Their ratio bounds the five-draw infimum from above. [Lean proof](Four/Upper.lean)

## Replaying the proof

[Bracket.lean](Bracket.lean) applies both estimates to measurable decisions in the original product model. It also allows different independent private seeds at the two horizons. The application uses the [shared project](../../monotonicity/lean/) and is independent of the two external cost estimates in the general theorem. This supplement was added after the paper and is separate from its original source archive.

Use Lean 4.19.0, Lake and Python 3.10 or later. From this directory, with the pinned dependencies available, run

```sh
here="$PWD"
cd ../../monotonicity/lean
lake build Prophet58.Empirical Prophet58.Seed
lake env python3 -I -B "$here/verify.py"
python3 -I -B "$here/verify.py" --controls
```

[The verifier](verify.py) checks the three supplementary sources, 70 imported project modules and three version or build files. It reuses the common library, compiles just the two supplementary modules in a temporary directory and checks the application. The [18 reports](verified.txt) use only propositional extensionality, classical choice and quotient soundness or subsets. The controls test the name order, omissions, repetitions and an unexpected axiom against that transcript. The recorded run used previously built project imports with matching pinned sources and new outputs for both supplementary files. A second run using separate builds gave the same 18 reports.

An independent internal reader reconstructed the decision weights and all ten endpoint margins. Enumerating the 1,024 possible ordered outcomes on the four reward values with their probabilities confirmed the prophet reward. Backward optimization gave the same online optimum.

Nazeeh Abdul-Hadi directed the investigation and requested a readable proof with exact checks at both horizons. OpenAI Codex prepared the example, supplementary formalization and verification. See the [paper's verification record](../review.md) for the scope of the general result.
