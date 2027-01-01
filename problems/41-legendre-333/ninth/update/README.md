# Additional checks of the eight-site case

This supplement keeps the hypotheses of [the signed-site paper](../paper.pdf). The words differ at exactly eight positions in a chosen alignment. One of the words, their half-sum or their half-difference has rational squared Fourier magnitude at a primitive ninth root of unity. Neither assumption is available for a general solution.

With the same normalization and arithmetic tests, **222 of 10,560 signed placements remain in 74 classes**. These are candidates for the eight disagreements. No choice of the other 325 signs is certified by survival.

## Change from the published table

The earlier list had 132 classes. Six additional certificates at order 111 remove 58 classes from that list. Each class comprises three placements under the action in Section 2 of the paper. The following indices start at zero in the original list of projections.

| Index | Test from Section 3 | Classes removed from the earlier 132 |
|---:|---|---:|
| 1 | Coprime divisor | 4 |
| 19 | Character equation | 6 |
| 49 | Relative norm | 13 |
| 69 | Coprime divisor | 10 |
| 78 | Relative norm | 15 |
| 85 | Relative norm | 10 |

Some of the placements excluded at order 111 had already been rejected by the order-333 test. The checker intersects the two filters in both orders. The surviving projections have indices 4, 55, 76, 153, 165, 172 and 173.

## Verify

In a checkout, use Python 3.11 or later with assertions enabled.

```sh
python3 -B check.py
python3 -B check.py --list
```

The first command verifies the original list using [the original checker](../anc/exception.py), verifies the six new identities and their prime certificates, then expands all remaining orbits and compares the two intersections. The second also prints the surviving classes as a JSON array on the last line. The certificate format in `more.json` matches `order111.json.xz`. Only the additional cases and prime proofs are stored here. The old paper, source archive and decoder still refer to the original 132 classes.
