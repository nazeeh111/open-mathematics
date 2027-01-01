# Learning with at most s leaves

`missing.py` uses only the Python 3.10+ standard library. Run this example from
its directory. The target is true when either block of four bits is all ones.

```python
from fractions import Fraction
from missing import learn, predict

def target(x):
    return int((x & 15) == 15 or (x >> 4) == 15)

result = learn(8, target, s=21, r=4, epsilon=Fraction(1, 4))
assert all(predict(result.tree, x) == target(x) for x in range(256))
assert (result.leaves, result.queries, result.restrictions) == (21, 106, 6480)
```

An oracle takes an integer from 0 through `2**n - 1` and returns 0 or 1.
Assume the target is increasing and has a tree with at most `s` leaves, no
repeated test along a path and at most `r` occurrences of each bit in the
whole tree. In the example, each of four ways the first conjunction can fail
leads to a five-leaf test of the second. The remaining branch returns one.
The learner gets just the oracle and numerical bounds. Use positive integers
for `s` and `r` and a `Fraction` strictly between zero and one for `epsilon`.
Zero input bits are allowed.

The output tree consists of leaves 0 and 1 and triples `(bit, low, high)`,
where `bit` is a one-bit mask. Every occurrence is written separately.
Under the promise, the tree has at most `s` leaves, depth at most `D` and
error at most `epsilon` on independent fair bits. The returned `empirical_error`
weights each estimated leaf error by its exact fair probability. It may differ
from true error. The output need not be increasing.

## Search and cost

`result.parameters` gives the depth limit, outside limit, counting parameters
and influence threshold. With base-two logarithms they are

\[
D=\lceil\log(16s/\epsilon)\rceil,\quad
m=\min(D,\lceil\log(64rD/\epsilon)\rceil),\quad
L=\lceil\log(128D^2/\epsilon)\rceil,\quad
\tau=\epsilon/(32D).
\]

Each new prime certificate costs at most \(n+1\) oracle calls, including
minimization. At most \(s\) primes occur. After covering the initial sample
and its single-bit flips, freeze the empty group and every union of opposite
cached primes meeting at one bit, each prime of length at most \(2D\).
`result.groups` lists these masks. The final count `result.primes` includes
certificates found later while estimating restricted functions.

On \(k\) free bits, set \(u=10D+\lceil\log(k+1)\rceil\).
Enumerate the uniform cube if \(k<2u\). Otherwise stream all pairs \(a,b\)
in the binary field of size \(2^u\), taking the low bits of \(ba^i\) in
increasing order of free positions, starting with \(i=0\). Restore the pins.
This gives absolute discrepancy at most \(2^{-10D}\) on every subcube.
The sample size can be impractically large even when few oracle calls suffice.

Within a group, histories reaching the same pins have the same legal next
steps. Either answer is possible on an unused group bit. The prefix may test
at most \(m\) bits outside that group. Each outside test must pass the estimated
influence threshold \(3\tau/4\). Thus the search can merge histories as it
goes. The example visits 6,480 of 6,561 restrictions. The 81 omitted ones pin
at least three zeros in each block. Every nonempty group includes just one
bit of one block, and after its first outside zero the remaining bits of that
block have zero influence.

The dynamic program considers any split with both children in the union of
restrictions. It adds integer costs after scaling all weighted errors to one
power-of-two denominator. For each restriction it keeps only leaf counts
that strictly improve the best cost. The total time bound is
\(2^{O(D+mL)}\operatorname{poly}(n+1)\),
allowing also polynomial cost in the bit lengths of the numerical inputs.

## Checks

Run `python3 -B check_missing.py`. All 199 increasing targets on zero through
four bits were learned exactly at independently computed minimum size. The
suite also checks the two-block examples, a nine-bit conjunction with error
\(1/512\) at depth limit eight and expansion of a synthetic 1,200-test chain.

Separate tests deliberately tighten the search limits. They compare 504
dictionaries against full histories and 1,452 budgets against a rational
recurrence, including the proof's skips and unresolved stops. With two
three-bit conjunctions, changing \(m\) from zero to one to two gives errors
\(3/64,1/64,0\) at \(D=6,\tau=1/5\). A reduced-precision test checks field
samples, 36,348 parity sums and 641 restrictions mixing the two sampling
rules. At theorem precision the suite checks a stream prefix and a separate
field word by a recurrence. The reduced settings carry no accuracy guarantee.
