# Products of two quartic characters

This is a negative search of one explicit family. The two words were evaluated at length 333. The test did not require any multiplier of the output signs. **The family does not exhaust Legendre pairs.**

## What was tested

Let $q=1331$, $K=\mathbb F_{q^2}$ and let $g$ generate $K^\times$. Put $h=g^{5320}$ of order $333$, and use the quartic character $\chi(g)=i$. Then $\chi(h)=1$. For $\alpha,\beta\in K^\times$ of norm different from one and $k$ a unit modulo 333, put

$$
 W_j=\chi(\alpha+h^j)\chi(\beta+h^{kj}),\qquad
 a_j=\Re W_j+\Im W_j,\quad b_j=\Re W_j-\Im W_j .
$$

The norm condition keeps the arguments nonzero and restricts the family. Keep rows of sums $1$ or $-1$ and normalize each separately. Multiplication of $W$ by a fourth root of unity or conjugation gives a signed permutation of the two rows and preserves the test.

## Why the parameter reduction covers this family

1. Write each field element as $g^a h^r$, $0\le a<5320$. Since $\chi(h)=1$, the factor $h^r$ just moves the argument. Translate $j$ to remove the first shift and retain **all 333** shifts in the second factor. The four forbidden exponents are the multiples of 1330. This leaves 5316 exponents on either side.
2. Exchanging factors and changing the index by a unit replaces $k$ by $k^{-1}$. Replacing $\beta$ by its inverse and negating its step multiplies the value by a fixed character, since $\beta^{-1}+h^{-t}=(\beta+h^t)/(\beta h^t)$. Raising the second argument to the power $11^2$ preserves its character and multiplies its step by $11^2$. Since $11^3=-1\bmod333$, these transformations realize the orbit of $k$ under multiplication by 11 and inversion. There are 19 orbits on 216 units. At this stage all choices of both field parameters are available.
3. For a fixed $k$, simultaneously raise the arguments to the eleventh power and reindex by the inverse of 11. The outcome is conjugated, with the same $k$. Invert both parameters and reverse indices to negate both exponents up to shifts and a scalar character. Thus the first exponent can be the least of $\pm11^j a\bmod5320$ for $0\le j<6$. There are 561 representatives. No further restriction is made on the second exponent or its shift.

The counts below refer to parameter settings after these reductions. They do not count inequivalent sign pairs.

| Condition, in sequence | Settings left |
|---|---:|
| All parameters | 18,868,860,252 |
| Both absolute sums one | 144,103,828 |
| Shift 1 | 8,878,364 |
| Through shift 2 | 548,409 |
| Through shift 3 | 34,048 |
| Through shift 4 | 2,082 |
| Through shift 5 | 130 |
| All 332 nonzero shifts | 0 |

## Reproduction

Run from this directory with assertions enabled, Python 3.10 or newer and a GCC or Clang C++17 compiler. Use the environment variable `CXX` for the compiler path.

```sh
python3 -B verify.py
python3 -B verify.py --smoke
python3 -B verify.py --all --cache /tmp/lp333-quartic
```

The first command checks the parameter ranges and the two phase tables, then reconstructs all 130 recorded survivors of shift 5 and checks every later shift by signed products. It cannot certify completeness of the earlier filters by itself. The second command also repeats one complete block in both programs. The last repeats all 114 blocks twice and resumes completed blocks in the chosen directory. Use a private cache with one process at a time. A marker is accepted only for unchanged source, input and expected output.

The first program represents the field as $\mathbb F_{11}[T]/(T^3+T+4)$ with $i^2=-1$ adjoined and $g=7+T+i$. It checks all powers before using their exponents modulo four. It packs the two phase bits and counts cyclic mismatches. The second uses $u=g-7$, with $(u^3-2u+4)^2+9u^4=0$. It enumerates the powers again in this basis, rotates the other factor and counts intersections of negative supports. Each implementation evaluates all nonzero lags of the 130 survivors. Their complete phase tables and all counts agree.

Each line of `blocks.txt` joins the two outputs with a vertical bar. Both start with the step, the half-open interval of first-exponent indices, the first seven counts above and the number of direct nonzero lag checks. The first then gives the number of failed shifts, score and three labels for a least-score result in the block. The second gives the least score followed by all results in groups of five (first exponent, second exponent, shift, number of failed shifts, score). The score is the sum of the squared errors in the 332 correlations after division by four. An empty block has score $2^{64}-1$.
