# Genuine commutator identities tested in the finite cover

The [tree exporter](ninth_guard_probe.py) starts from all 1,094 canonical weight-nine marking strings with unequal adjacent letters. The canonical labeling assigns marks in order of their first occurrence. The enhanced tree rules and one round of root Hall–Witt rotations certify 954 of those words as zero. They also give 3,590 tree equalities and four named zero nodes within weight nine.

The [cover verifier](ninth_guard_probe.g) checks every exported comparison under all 24 marking permutations in $U'$. Independently it applies the class-four rank-three law to fivefold simple commutators with total weight at most nine. Each of the three substituted inputs is a mark or a pair commutator, hence square-one in $G_4$. It also checks the class-five sixfold laws on four such inputs with two certified commuting pairs. These commute when a mark belongs to the defining pair of the other input. The [disjoint-pair class-five result](matching-finiteness.md) or the [adjacent-pair class-five result](matching-adjacent.md) applies to those four genuine square-one inputs.

All tree comparisons, 4,200 weighted rank-three tests and 39,048 weighted two-edge tests passed. This search produced no new relation in any layer of $U'$.

From this directory, with the same GAP and ANUPQ installation as the finite upper cover:

    PYTHONDONTWRITEBYTECODE=1 python3 ninth_guard_probe.py --guards > /tmp/ninth_guards.g
    gap -q -b -T -c 'G4NinthFile:="/tmp/ninth_guards.g";; Read("ninth_guard_probe.g"); ForceQuitGap(0);'

## Four-source involution templates

The [four-source probe](ninth_guard_probe_matching.g) gets one square-one marked word from each liftable $\gamma_4$ fibre in the exact [disjoint-pair](matching-finiteness.md) and [adjacent-pair](matching-adjacent.md) class-five groups. A finite marked breadth-first search recovers these words. Each word is square-one under a substitution by genuine involutions satisfying the corresponding commuting pattern.

The probe substitutes marks and pair commutators, requiring all four original marks to occur in the union of the substituted words' supports. It uses 12 disjoint-pair source tuples and 24 adjacent-pair tuples. The image of each template and its conjugate by a mark absent from the source list are paired with the four marks and eight rank-three involution templates in $U'$.

| Source pattern | Liftable source fibres | Distinct substituted images | Pair tests | Failures |
| --- | ---: | ---: | ---: | ---: |
| Disjoint | 244 | 2,492 | 59,808 | 0 |
| Adjacent | 216 | 3,228 | 77,472 | 0 |

This bounded check also leaves the order-$2^{268}$ cover unchanged.

    gap -q -b -T -K 768m -c 'Read("ninth_guard_probe_matching.g"); ForceQuitGap(0);'
