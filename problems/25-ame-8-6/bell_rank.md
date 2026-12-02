# Exact ranks of the rounded Bell tensor

The verifier constructs the 35 balanced flattenings of the tensor encoded by `bell_exact.txt`. Each has \(1296\) rows and columns. The rank check uses the table with SHA-256 digest `85d6108d6d25ca135d38ecd8d844ac1c8a6f4607004bb55511f12ffb119d7dd6`.

The entries, up to one common nonzero scalar, lie in \(\mathbb Z[\zeta]\), where \(\zeta=\exp(\pi i/3)\). The ring homomorphism to \(\mathbb F_{769}\) sends \(\zeta\) to \(361\). The verifier assembles each flattening directly from the encoded Weyl labels and performs Gaussian elimination in this field. A nonzero determinant modulo 769 proves the corresponding complex determinant is nonzero. It follows that the rounded tensor has Schmidt rank \(1296\) across every balanced cut.

Each output row gives the site mask, prime, and determinant residue. The mask contains the first site and exactly four sites. Its complement gives the transposed flattening.

```sh
shasum -a 256 bell_exact.txt
clang++ -O3 -std=c++17 bell_rank.cpp -o /tmp/ame25-bell-rank
/tmp/ame25-bell-rank bell_exact.txt
```
