# Why the dimension-fifteen table cannot come from a matrix

The [saved table](feasible_line15.json) passes 354 occupancy inequalities. There is a shorter way to see what it loses. **Fifteen columns split into two groups give at most 56 pairs across the split.** One side of the table would need more than 85. This remains impossible even for averages of many different systems of columns.

## Count the pairs

A column has *weight* $i$ if it has $i$ nonzero entries. Choose a set $S$ of weights. Put a column in the first group if its weight lies in $S$. If the first group has $c$ columns, let $B$ count pairs crossing the split and $I$ count pairs inside the first group. Then

$$B=c(15-c),\qquad I=\binom c2.$$

The two useful bounds follow from products of consecutive integers.

$$56-B=(c-7)(c-8)\ge0,\qquad 14+12I-B=7(c-1)(c-2)\ge0.$$

Both inequalities are linear in the two pair counts. They therefore persist when we average the counts. In particular the bounds survive exchanging a matrix with its inverse.

| Side | Weights in the first group | Mean internal count | Mean crossing count | Upper bound |
|---|---|---:|---:|---:|
| $W$ | 9 | 0 | 25.6025… | 14 |
| $V$ | 4, 10, 14 | 4.3988… | 85.1335… | 56 |

The first row is especially direct. If the average internal count is zero, no positively weighted presentation can have two weight-nine columns. One such column has just fourteen partners.

## Read the numbers from the file

$W$ records the graph of the matrix and $V$ its dual, with the two orientations averaged. In either orientation there are fifteen columns. Each row of the corresponding list in `profiles` gives three counts $z,s,t$, four more counts for mixed directions, and a rational multiplicity. The two endpoint weights are $15-z-s$ and $15-z-t$. Add the multiplicity once to $B$ if exactly one endpoint is in $S$, and once to $I$ if both are in $S$. In both rows of the displayed table the chosen set separates every unequal pair of endpoint weights with positive multiplicity. It therefore gives the largest crossing sum possible from that profile list. The multiplicities sum to $\binom{15}{2}=105$. As a separate check, the number of incidences $B+2I$ equals fourteen times the mean number of selected columns, obtained by dividing the corresponding entries of the first nonzero weight row by four.

The crossing counts have a common denominator $D$. With exact integer arithmetic the two excesses are

~~~text
D                 507482726011660664823158223767437712728
D (B_W − 14)     5888070420626982139357275132764438802073
D (B_V − 56)    14784758428087413272789123477289447796597
~~~

More generally, for each integer $1\le k\le14$,

$$7k(k+1)+(14-2k)I-kB=7(c-k)(c-k-1)\ge0.$$

This is the [adjacent-integer histogram test from the order-fourteen work](https://github.com/nazeeh111/open-mathematics/blob/cffa2ad53023252fc6e78f285897f76266e4561d/problems/27-alon-jaeger-tarsi/dimension13/histogram14.py#L79-L86), written in terms of pairs. Taking $k=1,7$ gives the displayed tests. The earlier occupancy tests group **coordinates** by support. The split here groups **columns** by their weights.

## Reproduce both contradictions

Run the following in this directory with Python 3.11 or later and Lean 4.33.1. No mathlib import is needed here.

~~~sh
python3 -IB pair_cuts.py
lean -DwarningAsError=true PairCuts.lean
~~~

[Python](pair_cuts.py) reads the JSON directly, checks both fractions against the Lean inputs and tests all sixteen group sizes for each $k$. [Lean](PairCuts.lean) proves the two bounds for every group size, sums them over arbitrary finite lists and rules out the two specified rational averages. Clearing denominators represents any rational mixture by such a list. All four printed axiom lists are empty. Parsing the JSON and interpreting the profile convention are outside Lean.

This rejects one proposed table. The [unrestricted theorem and the separate product theorem](https://github.com/nazeeh111/open-mathematics/tree/main/problems/27-alon-jaeger-tarsi) settle the matrix problem and the extra-form question in both ranks 11 and 12.
