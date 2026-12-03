# Odd multiplier symmetries at lengths 164, 202 and 226

Let a row have multiplier group $H$ about center $c$ if its letter at $i$ equals its letter at $c+h(i-c)$ modulo $n$ for every $h\in H$. The following groups act on the index set of cyclically numbered rows. Complementarity throughout the conclusion uses ordinary, nonwrapping lags.

| Length | $H$ (units modulo the length) | Possible centers modulo | Center fixed by reversal |
|---:|---|---:|---:|
| 164 | 1, 37, 57, 133, 141 | 41 | 20 |
| 202 | 1, 87, 95, 137, 185 | 101 | 50 |
| 226 | 1, 49, 109, 129, 141, 143, 219 | 113 | 56 |

**Two-row exclusion.** At each listed length a binary aperiodic complementary pair cannot have both rows invariant under the displayed group, even with independent centers. The groups are the unique subgroups of order five, five and seven, respectively, in the three unit groups. These exhaust the possible prime divisors of odd order in the respective unit groups. The [single-selector exclusion](centered_multiplier.md) also rules out group invariance of either agreement mask, even when the rows themselves have unrestricted symmetries. At 202 and 226, the [odd-half symmetry theorem](../odd-affine-symmetry.md) leaves exactly the identity and the complementing mirror on each mask. Rows without the excluded symmetries remain candidates.

## A necessary test for any individual row

For a binary input row $A$ of length $n$, write $a_k$ for its ordinary autocorrelation at lag $k$. Define the integer polynomial
$$D(t)=n-\sum_{k=1}^{n-1}a_kL_k(t),\qquad L_0=2,\quad L_1=t,\quad L_{k+1}=tL_k-L_{k-1}.$$
At $t=z+z^{-1}$, this evaluates to $2n-A(z)A(z^{-1})$. A complementary partner $B$ would give $D(z+z^{-1})=B(z)B(z^{-1})$.

Suppose that, in an odd prime field, $t^2-4$ is a nonsquare, $D(t)=0$ and $D'(t)\ne0$. The polynomial $q(z)=z^2-tz+1$ is irreducible. Its two roots are inverses and field conjugates. If either were a root of $B$, both would be roots, so $q^2$ would divide $z^{n-1}B(z)B(z^{-1})$. On the other hand $z+z^{-1}-t=q(z)/z$, so a simple root of $D$ gives exactly one factor of $q$ in $z^{n-1}D(z+z^{-1})$. This excludes every binary partner.

Đoković and Kotsireas give six periodic pairs at these three lengths in Sections 3.4–3.6 of their paper. Expanding their orbit representatives reproduces the periodic autocorrelations at every shift. Form every cyclic shift of every invertible decimation of either row, retaining one copy of identical sign words. Every resulting row passes the obstruction above at some prime at most 73. A global sign flip and reversal preserve the test. Multiplying both rows of a hypothetical Golay pair by $(-1)^i$ also preserves complementarity, so the componentwise alternating images of the tested rows are excluded as well. [Published orbit representatives](https://arxiv.org/abs/1310.5773)

| Length | Distinct affine images | Classes up to reversal | Largest prime needed |
|---:|---:|---:|---:|
|164|15,744|7,872|71|
|202|8,080|4,040|61|
|226|14,464|7,232|73|

The first checker computes autocorrelations by counting unequal bits and evaluates the recurrence and its derivative. The independent checker constructs the ordinary integer polynomial by exact convolution, evaluates in a quadratic field and checks the remainders modulo $q$ and $q^2$. Its output includes a digest of the individual witnesses. [First checker](../periodic_row_obstructions.py) · [Independent checker](../periodic_row_crosscheck.py) · [Counts by prime](../certificates/periodic-rows.jsonl)

## Independent centers

Encode a sign as a bit and write $a_i,b_i$ for the row bits. Complementarity forces their agreement selector to choose one site from every reflected pair. Thus for $0\le i<n/2$,
$$a_i+a_{n-1-i}+b_i+b_{n-1-i}=1\pmod2.$$
For completeness, at each positive lag $k$ the number of indices with $(A_iB_i)(A_{i+k}B_{i+k})=1$ is even, since the sum of their signed contributions is zero. The product of all the $(A_iB_i)(A_{i+k}B_{i+k})$ is therefore $(-1)^{n-k}$. Dividing two consecutive products leaves the reflected pair. [Mirror lemma and regular-selector descent](../paper.pdf)

For independent centers, put one unknown bit on each orbit of each row and substitute into the displayed affine system. There are 36, 42 and 34 orbits per row, respectively. Centers differing by $n/\gcd(n,h-1:h\in H)$ give the same action. Reversing one row changes its center from $c$ to $-1-c$. Row interchange also preserves every ordinary lag.

For distinct centers which are not reflections, eliminate the second row from the system and enumerate the projected first-row space. Either orientation is valid. The checker chooses the smaller projected space. With highest-bit pivots and the second-row variables ordered highest, precisely the reduced equations having a first-row pivot constrain this projection. Every solution to those equations extends by solving the remaining pivots in ascending order.

| Length | Unordered distinct nonreflected center pairs by projection dimension | Distinct projected rows after the two sum tests |
|---:|---|---:|
|164|720 of dimension 4, 80 of dimension 12|12,000|
|202|5,000 of dimension 2|0|
|226|6,272 of dimension 2|0|

At $z=1$ and $z=-1$, a Golay pair has two squared row values summing to $2n$. Applying this condition separately at both sites gives the last column. All 12,000 remaining rows admit the simple-root obstruction above. This part of the proof puts no further condition on their potential partners.

For equal or reflected centers, first reverse one row if needed to align the centers. Their agreement selector is invariant under the common action, and its reversal is its complement. If the center differs from its reflection, then the selector is invariant under actions about both centers. Their quotient gives translation by $(1-h)(2c+1)$. For any nonidentity $h$ here its gcd with $n$ is $n/p$ for the odd prime $p=41,101,113$, respectively. The selector thus repeats every four sites at length 164 or every two at the other lengths. The reflected-pair rule forces alternating constant blocks of width one or two. Such a regular selector gives a binary pair of half the length by the regular-selector descent. Length 82 is excluded by Borwein and Ferguson, and the odd lengths 101 and 113 are excluded by the odd-length obstruction. [Classification below 100](https://doi.org/10.1090/S0025-5718-03-01576-X)

At the single center fixed by reversal both agreement selectors are invariant. The ordinary binary polynomial identity for these selectors gives a separate exact enumeration at that center. [Centered calculation](centered_multiplier.md)

From the problem folder, the following commands reproduce the separate counts.

~~~sh
python3 periodic_row_obstructions.py
python3 periodic_row_crosscheck.py
python3 length164/affine_multiplier.py
~~~

[Counts and projection dimensions](../certificates/affine-multiplier.jsonl)

Lean 4.19 verifies the derivative obstruction for a reciprocal-root norm, including Horner evaluation and the trace recurrence chain rule. Its domain and coefficient-fixing endomorphism hypotheses state the algebraic laws used in the proof. The finite fields, the reduction of actual Golay complementarity to the norm identity, and each numerical row witness are checked outside this module. [Lean source](../lean/PeriodicRowObstruction.lean)
