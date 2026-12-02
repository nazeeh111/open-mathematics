# Exact balanced-cut ranks of the rank-five near tensor

The [determinant table](five_ranks.tsv) records one nonzero finite-field determinant for every balanced cut of [the rounded rank-five tensor](five_near_z.bin). Thus the Schmidt rank is exactly \(1296\) across each of the 35 complementary cut pairs. The coefficient file has SHA-256 digest `4548973d1990c907ff0c44f7c7c245a303da3ad959bc6f96c7c229b4659b6ab4`.

The determinant table has SHA-256 digest `4948947b2a43d0befa202162c5f3935da043ac5d41c0fdc1fe35d9ba9ff36547`. The verification run took 10.56 seconds.

The [verifier](five_ranks.cpp) builds the binary stabilizer basis by propagating the five generator eigenvalue equations along computational orbits, with phase \(+1\) at each orbit's least seed. It checks that there are eight orbits, each of size sixteen. For each qutrit row and supported binary word, it combines the two sectors with local index \(3b+t\) and places the corresponding Gaussian-integer coefficient directly in the physical flattening. Site indices increase from the least significant digit on either side of a cut. The common normalization factor \(1/(4\sqrt{536890537})\) does not affect rank.

The determinant check uses the homomorphism \(\mathbb Z[i]\to\mathbb F_{769}\) given by \(i\mapsto62\), where \(62^2=-1\bmod769\). A nonzero determinant residue proves the corresponding Gaussian-integer and complex determinants are nonzero. The result applies to the rounded tensor whose exact marginal purities are tabulated separately. [Purity certificate](five_near.md)

```sh
shasum -a 256 five_near_z.bin
c++ -O3 -std=c++17 five_ranks.cpp -o /tmp/ame25-five-ranks
/tmp/ame25-five-ranks five_near_z.bin | diff -u five_ranks.tsv -
```
