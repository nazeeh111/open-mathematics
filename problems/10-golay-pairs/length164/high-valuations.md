# Exclusion when the two nonlinear valuations sum to six or more

Let $f,g$ be the two reciprocal irreducible factors of $J_{41}$ over the binary field, with little-endian masks $17\mathrm{ce}7\mathrm{d}$ and $1\mathrm{b}4\mathrm{e}5\mathrm{b}$ in hexadecimal. For a selector $S$ write $a,b$ for their multiplicities in $\gcd(S,J_{164})$. Thus $0\le a,b\le4$. **Neither agreement selector of a binary aperiodic Golay pair at length 164 can have $a+b\ge6$.**

Both multiplicities would then be at least two. The [half-row reduction](README.md) gives precisely two forms. With $K=1+z^{82}$ and $J=J_{82}$ the selector is either $S=KB+z^{82}J$, where $B$ is a palindrome of width 82 and the order at $1+z$ is one, or $S=KB$, where $B+B^*=J$ and this order is two. Normalize $B_0=1$. In the first case $S/J=(1+z)B+z^{82}$ and in the second $S/K=B$. The condition on the sum of multiplicities is exactly divisibility of the indicated quotient by at least one of $g^2,fg,f^2$. Each divisibility condition on the 40 free bits of the half-mask leaves 20 free bits, as verified by elimination. Divisibility by $f^2g$ or $fg^2$ leaves 10 bits; divisibility by $f^2g^2$ fixes the mask. Inclusion-exclusion gives $3\cdot2^{20}-2\cdot2^{10}=3,143,680$ distinct first masks in each case.

For a fixed support $S$, label one side of the disjoint sparse partition by $u_i$, fixing $u_0=0$ by interchange. At lag $k$ let $E_k$ be the edges $(i,i+k)$ with both ends in $S$. An exact solution needs an even number of same-side edges at every lag. Hence the binary linear system
$$\sum_{(i,j)\in E_k}(u_i+u_j)=|E_k|\pmod 2.$$
To represent the system in 82 variables, give $i$ and $163-i$ the same variable address; only one belongs to $S$. The checker constructs ordinary edge incidences with two 82-bit blocks and tests all lag equations by Gaussian elimination. A repeated half always admits the partition by lower versus upper block. It yields the regular second selector with 82 initial ones. When the normalized system already has rank 81, this is the unique solution.

For every other feasible mask with a nonregular first selector the second replay constructs the full kernel using ordinary physical indices. It tests $ST=J_{164}(S\cap T)$ directly and exhausts every sign case remaining after regular descent. Counts below remove identical first masks in overlaps between the three divisibility spaces. The order-two column omits cases with only the known regular partner.

| Stage | Order one | Order two |
|---|---:|---:|
| Distinct emitted first masks | 2,330 | 488 |
| Regular first masks among those emitted | 1 | 2 |
| Regular second selectors from emitted nonregular masks | 2,046 | 486 |
| Sign parity contradictions | 1,045 | 812 |
| Further contradictions modulo eight | 10 | 0 |
| Rejected by exhaustive remaining signs | 1 | 0 |

An independent search with disjoint ownership of the three order-two classes reproduced the complete set of 812 nonregular ordered pairs and a contradictory subset of the original lag equations for every one. The order-one and order-two searches are external to Lean. [Input basis construction](high_valuations.py) · [Compiled rank scan](high_valuations.cpp) · [Ordinary sign replay](high_valuation_signs.py) · [Counts for all three input spaces](../certificates/164-high-valuations.json)

From the problem folder:

~~~sh
dir=.fold-run/high-valuation-check
mkdir -p "$dir"
c++ -O3 -std=c++17 length164/high_valuations.cpp -o "$dir/scan"
for e in 1 2; do
  for r in 0 1 2; do
    python3 length164/high_valuations.py "$e" "$r" > "$dir/$e-$r.in" || exit 1
    "$dir/scan" "$e" 0 1048576 < "$dir/$e-$r.in" > "$dir/$e-$r.rows" 2> "$dir/$e-$r.log" || exit 1
  done
  python3 length164/high_valuation_signs.py "$dir" "$e" || exit 1
done
~~~
