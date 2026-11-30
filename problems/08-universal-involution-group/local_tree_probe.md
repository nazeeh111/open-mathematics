# Exact local normal forms for the weight-eleven tests

The verifier treats a commutator tree as an expression on smaller square-one subtrees. A local expression uses at most four such subtrees as marked inputs and at most five occurrences of those inputs. The input count is local. A local input can itself represent a large marking commutator.

For three inputs, the [probe](local_tree_probe.py) evaluates the local expression in the exact rank-three universal group. When a pair of inputs is already known to commute, it can also quotient that model by their commutator and by the fourth power of the product of their pair product with the third input. Both additional relations hold for the given inputs, so the smaller model still maps to the subgroup they generate.

For four inputs, the probe requires two proved commuting pairs. The [table exporter](local_tree_forms.g) calculates 1,525 commutator trees in each of the exact order-$2^{18}$ groups for [disjoint](matching-finiteness.md) and [adjacent](matching-adjacent.md) commuting pairs. Evaluation to identity in one of those groups proves that a substituted ambient tree vanishes. If two ambient trees use the same local marked inputs and have the same value in the same local model, they are equal in the marked group. This checks exact products and commutators beyond the previously used class bounds.

Each pass adds the proven identities to the Hall–Witt vanishing graph. A newly vanishing commutator between local inputs can then justify a commuting pattern on the next pass. For hypothesis compression, the probe starts from the unconditional consequences and the proposed retained words. It verifies that their closure contains all 311 words from the previous sufficient list. Thus every deleted hypothesis follows from the final list.

At root-rotation depth ten the commutation closure stabilizes on pass three, with 7,639 zero nodes and 6,136 local equality links. It proves 42 of the original words vanish unconditionally. Removing hypotheses derivable from the others leaves **247 sufficient tests**. Their sorted digit strings, one per line with trailing newlines, have SHA-256 fingerprint `012730342d394563b9958431dab4b334b3d8bcf780986a00c0f5304fa3454a82`.

The stabilized graph still has unresolved roots. The 247-test count is a sufficient list for finiteness and carries no minimality claim.

Run from this directory with the same GAP and ANUPQ installation as the finite cover. The tests use the exact local groups proved earlier. They do not test the remaining words inside the maximal finite quotient of $G_4$.

    PYTHONDONTWRITEBYTECODE=1 python3 test_basis.py --weight 11 --depth 10 --pair-guards --list > /tmp/g4-local-311.out
    gap -q -b -T -K 768m -c 'Read("local_tree_forms.g"); ForceQuitGap(0);' > /tmp/g4-local-tree-forms.out
    PYTHONDONTWRITEBYTECODE=1 python3 local_tree_probe.py /tmp/g4-local-311.out /tmp/g4-local-tree-forms.out --depth 10 --passes 8 --list

The [verified list](weight-eleven-tests.txt) uses digits 0 through 3 for the four marks in left-normed commutators.
