# An embedded rank-three group times an elementary abelian group

Let \(F=\langle a,b,c\rangle\) in \(G_4\), so \(F\cong G_3\) has order \(2^{11}\) by deletion. There are 33 explicit independent square-one words that commute with \(F\) and with one another in \(G_4\). They generate a subgroup \(E\cong C_2^{33}\) inside the kernel of deletion of \(d\). Thus \(G_4\) contains an embedded \(F\times C_2^{33}\) of order \(2^{44}\).

Write \(1,2,3,4\) for \(a,b,c,d\), and interpret each string as a left-normed commutator. The basis in acquisition order is below.

```
12314123
12314132
1231421
1231421432
12314231
1231431
1231431423
12314321
12343132
1234313241
1241341324
1243414231
14231232
14231323
1423212
1423212431
1423242134
1423432312
14243123
1424321342
13242123
1432313
1432343124
1432423213
14342132
1434231243
21324231
2132432
21324312
21343231
24132313
2431323
24341231
```


Every word is square-one because the commutator of two square-one elements is the square of their product in an admissible group. Each word deletes to the identity since it contains \(d\).

The [ordinary word scan](fixed_word_lifts.py) visits 6,808 canonical strings with \(d\) of weight at most ten. The tree calculus merges these into 1,166 nonzero nodes, with 73 proved to commute with \(a,b,c\) directly. The [exact local tables](local_tree_forms.g) and bounded Hall–Witt rotations prove another 38. Their matching and adjacent tables apply by the [ordinary two-edge finiteness and exact descent](matching-adjacent.md). The SHA-256 of the sorted 111 digit strings, each followed by a newline, is `247601d2a0147e6a6961ab0b49d67f5db00cf73ce58e7271188a94d7502c71a1`. Relabeling \(a,b,c\) gives the 666 candidates for the [finite-image rank calculation](fixed_word_lifts_simple.g). That calculation checks their images inside the deletion kernel of the exact finite image \(M\), and selects the 33 independent images listed above. The separate [ordinary pair verifier](fixed_word_lifts_pair.py) reads the literal selected words and proves each of their 528 commutators trivial by the [tree calculus](weight-eleven.md). Independence in \(M\) implies independence in \(G_4\). Deletion fixes \(F\) and kills \(E\), so \(F\cap E=1\), and their mutual commutation gives the indicated embedding.

From this directory, using GAP with ANUPQ, run the following commands.

```sh

gap -q -b -T -K 768m -c 'Read("local_tree_forms.g"); ForceQuitGap(0);' \
    > /tmp/g4-local-tree-forms.out
PYTHONDONTWRITEBYTECODE=1 python3 fixed_word_lifts.py --weight 10 \
    --tables /tmp/g4-local-tree-forms.out > /tmp/g4-fixed-simple-words10.g
gap -q -b -T -K 768m -c \
    'FLSimpleFile:="/tmp/g4-fixed-simple-words10.g";; Read("fixed_word_lifts_simple.g"); ForceQuitGap(0);' \
    > /tmp/g4-fixed-word-lifts-simple.out
PYTHONDONTWRITEBYTECODE=1 python3 fixed_word_lifts_pair.py /tmp/g4-fixed-word-lifts-simple.out
```


## Further fixed words

The [local-pattern construction](fixed_word_lifts.g) starts with a square-one \(t\) in the exact group on \(a,b,d\) that centralizes \(a,b\) and deletes to 1. The tuple \((t,a,b,c)\) has two adjacent commuting pairs, so a square-one word in the centre of the exact adjacent model gives another genuine fixed word. Taking words that delete to 1 when \(t\) is deleted puts all candidates in the kernel of deletion of \(d\). The three choices of the shared pair in \(F\) are tested. These pattern words span a dimension-18 subspace in \(M\). Together with the simple words they span dimension 42 in \(M\).

In particular, some local-pattern word \(z\) has image outside the image of \(E\). The conjugates of \(z\) by \(E\) commute pairwise, since \(E\) is elementary abelian and an involution commutes with its conjugate by any involution. Hence \(\langle E,z\rangle\) is finite, with image of order \(2^{34}\) in \(M\). It lies in the deletion kernel and centralizes \(F\), giving a finite subgroup \(F\times\langle E,z\rangle\) of \(G_4\) of order at least \(2^{45}\).

The [automorphism check](fixed_word_lifts_action.g) finds that replacing \(d\) by \(d^f\) for \(f\in F\) preserves the dimension-33 simple image. It suffices to check the generators \(a,b,c\) of \(F\). All 21 tested local central-multiplier automorphisms also preserve that image. With `FLUseCombined := true;;` before reading the script, the same three conjugations enlarge the combined dimension-42 image to dimension 45. These latter dimensions concern the finite image.

The pair verifier also accepts an arbitrary square-one fifth mark \(d'\) commuting with \(d\), and certifies all 1,089 mixed commutators between the basis and the basis with \(d\) replaced by \(d'\). Run it with the additional flag `--commuting-replacement`. The two families therefore generate an elementary abelian group together whenever this ordinary commutation hypothesis on the two marks holds.

The [commutator replacement check](fixed_word_lifts_replacement.g) takes \(d'=[d,u]\) for the 12 distinct nonidentity simple commutator values on \(a,b,c\) through weight four. Each \(d'\) is square-one and commutes with \(d\) in the local dihedral group on \(d,u\). Their images all lie in the original dimension-33 simple span.
