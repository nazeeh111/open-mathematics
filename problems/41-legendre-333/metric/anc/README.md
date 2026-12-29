# Recognizing a pair from distances

The article starts with an unlabelled table of Hamming distances between
all the translates of the two words. At the stated lengths, including
333, the table determines the two layers and their common cyclic action.
The proof of the theorem is independent of the programs. It does not
decide whether a pair exists at 333.

Run these commands from this directory with Python 3.10 or later and
assertions enabled. No third-party packages are needed.

```sh
python3 -B verify.py
python3 -B draw.py
```

* The first program checks the arithmetic examples. The two larger
  prime tests include 7 and 11 dividing the candidate integer to at
  least the second power. In each case at most one column count remains.
* At length 45, it computes the sums and every lag from both signed
  products and bit counts. It scrambles the 90 translates, then enumerates
  all isometries by matching distances without telling the search which
  translate belongs to which layer. It compares the full list of 90
  permutations with the permutations predicted by the two multipliers.
* At length 1773, it constructs the words over the field of size 3547,
  checks every lag twice and enumerates all common multipliers. The
  isometry count at this length uses the theorem.
* The second program reconstructs both panels in Figure 1 from distances
  and checks them against `../parity.tex`. It uses the same fixed shuffle
  as the first program. Both panels have 42 dark cells in every row.

To typeset the article, extract the bundle into an empty directory.
In the directory containing `paper.tex` and `parity.tex`, run
`pdflatex -halt-on-error paper.tex` three times.
