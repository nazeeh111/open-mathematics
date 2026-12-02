# An opt-in class-six tree guard

The [ordinary tree reducer](tree_reduction.py) can use the [exact finite local group](class-two-triple.md) on four square-one inputs when three of them generate a group of class at most two and contain a commuting pair. For a four-atom cover, it searches triples $u,v,w$ with $[u,v]=1$ and $[[u,w],v]=1$. The rank-three cyclic equality gives $[[v,w],u]=1$ as well. The pair commutators already commute with their two arguments, and $[u,v]=1$, so all pair commutators of the triple are central in its subgroup. The four atoms therefore generate a group of class at most six. A covered bracket tree with more than six local leaves is zero.

The additional test runs only if the cover has four atoms and more than six leaves. The reducer records the formal expanded weight of each nonzero node and checks that every equality used during normalization preserves that weight. The sum of the weights of the distinct atoms of a cover is at most the expanded weight of the parent bracket. Establishing the extra premise uses only three of the four atoms. Their total expanded weight is strictly smaller, so the new recursive calls reduce weight even when the intermediate bracket produces a new tree node.

Use `--class-six-guard` with [central_word_lifts.py](central_word_lifts.py), [upper_central_word_lifts.py](upper_central_word_lifts.py), or [local_tree_probe.py](local_tree_probe.py). The old options and default runs continue to use the earlier guards. The default seeded central output was rechecked byte for byte against the original certificate.

## Lift checks

With the same 111 fixed-word certificates used in the earlier calculation, the new flag increases directly certified central words from 36 to 52. Forty of the supplied fixed words pass the last commutation test, giving 53 words in the union. The sorted union has SHA-256 digest `97b2842138ecef4c96b424cbb06dbfa3e580e4d06dd8ad6bce37de9d9b4dbad9`. The upper-central check gives the same 12 words in each of weights seven, eight and nine, and extends the weight-ten list from 48 to 56. The existing weight-ten central image already spans its 12-dimensional factor.

For $s=[a,b,c,d,a]$, enumerate all suffixes on the four markers through length six. Use the certified upper-central words under all marking permutations to discharge a tail once its remaining upper-central height is certified. The counts of uncovered tails by suffix length are:

| Length | Original guards | Class-six guard |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 3 | 3 |
| 2 | 8 | 8 |
| 3 | 22 | 22 |
| 4 | 52 | 48 |
| 5 | 126 | 117 |
| 6 | 313 | 284 |

These checks leave the membership of $s$ in $Z_6(G_4)$ undecided. One remaining weight-eleven tail is `12341213241` in one-based marking digits.

## Finite-residual tests

Running the same exact local normal-form pass on the original 311 hypotheses certifies 46 of them as zero. The [new sufficient list](weight-eleven-class-six-tests.txt) has 241 entries, down from 247. Its sorted, newline-terminated digit words have SHA-256 digest `2b981efc03bb93acdf0f527003ef483f444f3781f8f1f1fd6efd9eb2a6705166`. The verifier restarts the consequence calculation with only those 241 hypotheses and the unconditional seeds, then checks all 311 original roots.

Generate the original input and local tables as in [the local tree calculation](local_tree_probe.md), and add the flag to the final command:

    PYTHONDONTWRITEBYTECODE=1 python3 local_tree_probe.py /tmp/g4-local-311.out /tmp/g4-local-tree-forms.out --depth 10 --passes 8 --class-six-guard --list
