# Postselection on the nine-party mixed-phase catalogue

For every one of the 213 nine-party tensors in Pandya's mixed-phase search, a measurement of any one site along any rank-one ray fails to give AME(8,6). The same holds at every angle of the three reported Ising phase curves. Pandya distinguishes 212 local-unitary and permutation classes among the 213 base records and distinguishes the earlier Kitamura tensor from them. The published AME property of the parents and curves also lets the [local-filter argument](nine_projection.md#additional-local-filters) exclude all subsequent product filters on the eight retained sites. [Pandya, section V](https://arxiv.org/html/2612.00509v1#S5)

## Base records

Use the [exact postselection equations](nine_projection.md) with each record's matrices G,B,H,C. For every site the verifier selects 35 linearly independent off-diagonal equations modulo seven. They are linear equations on the 36 entries of the single-site measurement effect. Since their coefficients lie in the sixth cyclotomic integer ring, independence after reduction proves independence over the complex numbers. The complex trace of each certified constraint is zero. Indeed tracing the five exterior sites for differing retained words factors into five single-site sums. The code checks that at least one sum vanishes in the integral basis $(1,\exp(\pi i/3))$. Thus the common kernel of the selected equations is precisely the scalar matrices. It contains no nonzero rank-one effect.

## Continuous phase curves

The deformation is $D(t)=\exp(it Z_iZ_j)$ with $Z_i=(-1)^{x_i}$ for the local binary digit $x_i$. For measured site k outside the edge, keep an equation if both edge ends belong to the retained four-set S or both are outside S. The phase then gives only an overall scalar on the equation or cancels entirely. For a crossing edge it also cancels whenever the two retained words share the binary digit at the retained endpoint. For k on the edge, require its partner to be in S with binary digit zero in both words. The gate then acts on k by the same single-site unitary $\exp(it Z_k)$ in every selected equation. It changes the measurement effect by a common unitary conjugation, preserving the scalar kernel.

The restricted rank is 35 for all nine sites of each of the three curves. These finite calculations certify every real t without sampling angles.

| Base record | Edge (zero-based) |
|---|---|
| N9_s0507_i009 | 4, 8 |
| N9_s1101_i011 | 0, 7 |
| N9_s1106_i022 | 1, 2 |

## Replay

The [pinned dataset](https://github.com/palashpandya/ame-constructions-composite/blob/01b2d53569ff9069d200d5086b7efe44c9f506a5/data/ame_9_6.jsonl) has SHA-256 `997c6d7cdf1beb95a0279cb61ce9dec47b9ab9a64c2b5f28ecee7eaf9f41db95`. The [family records](https://github.com/palashpandya/ame-constructions-composite/blob/01b2d53569ff9069d200d5086b7efe44c9f506a5/data/families.json) have SHA-256 `f06c32c96368fcabf5fe440f743412281c148119438568b68b07b8a59c95f1ac`. Run from the problem folder.

```sh
curl -fLo /tmp/ame25-nine.jsonl https://raw.githubusercontent.com/palashpandya/ame-constructions-composite/01b2d53569ff9069d200d5086b7efe44c9f506a5/data/ame_9_6.jsonl
python3 nine_catalogue.py /tmp/ame25-nine.jsonl > /tmp/ame25-nine-matrices
c++ -O3 -std=c++17 nine_catalogue.cpp -o /tmp/ame25-nine-catalogue
/tmp/ame25-nine-catalogue < /tmp/ame25-nine-matrices
/tmp/ame25-nine-catalogue --families < /tmp/ame25-nine-matrices
```

Each output line lists a parent ID followed by nine ranks, one for each measured site. The 213-line base output has SHA-256 `16a3a0e66807e7ca8f8ca5ebf1f85cf7b546d8f32ab4edd8c9f0cffd4b723b67` with Unix line endings. Each completed rank test is exact. The seeded search can select different independent rows across standard-library implementations and raises an error if it exhausts its search budget. These results leave other nine-party tensors and other ways of constructing the eight-party state open.
