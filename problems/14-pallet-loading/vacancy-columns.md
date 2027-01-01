# What vacancy counts determine in pallet loading

The [paper](vacancy-columns.pdf) gives an arithmetic way to certify a packing on a sufficiently wide pallet. The certificate tells us **which columns have empty cells and how many**, up to a shift of each block by a multiple of the tile area. It omits every tile position, every vacancy ordinate and the spacing between blocks.

For $3\times4$ tiles on a pallet of width 649, the area test permits one empty unit square at each of two heights. The answers differ.

| Height | Requested tiles | Result | Reason |
|---|---:|---|---|
| 25 | 1,352 | Fits | The column with the vacancy has room for two stacks of heights 13 and 12. |
| 13 | 703 | Impossible | Even the smallest admissible stacks need height 25. |

[Figure 1](vacancy-columns.pdf#page=2) shows how the stacks meet. At height 25 the word **0100000101** suffices. Its five two-bit fields say that one block of length one starts at residue zero modulo both tile sides and leaves one empty cell. The geometric replay chooses column 312 when it constructs this small example.

## Check the ten bits

With Python 3.10 or newer, run the following from this problem directory. The [arithmetic verifier](clean_columns.py) uses only the standard library.

~~~python
from clean_columns import threshold, verify

word = "0100000101"
assert verify(649, 25, 3, 4, 1352, word)
assert not verify(649, 13, 3, 4, 703, word)

a = 2**4096 + 1
b = a + 1
P = a*b
H = 2*P + 1
W = threshold(H, a, b, 1) + 1
assert verify(W, H, a, b, (W*H-1)//P, word)
~~~

Rejecting one word usually leaves other possibilities open. At height 13 the two modular vacancy tables force a unique candidate record [in Section 4](vacancy-columns.pdf#page=7). The restriction that both tile lengths exceed two matters. For a $2\times3$ tile on a $229\times7$ pallet the alternative word **0101000101** certifies 267 tiles.

## What the test covers

The verifier takes the two pallet lengths, two tile lengths, requested count and a bit string, in that order. It divides all lengths by the common divisor of the tile sides, rounds the pallet dimensions down and uses the longer pallet axis first. Call the normalized lengths $W,H$ and $2\le a<b$, the tile area $P=ab$, and the unused area $K=WH-nP>0$.

A packing is *clean* when for each modulus $m=a,b$ some column residue modulo $m$ has no vacancy. The missing residues may differ. At or above the threshold computed by `threshold(H, a, b, K)`, the verifier accepts precisely the records of clean packings. Every packing is clean if $K<a$ or both bar bounds are tight with positive waste. For bounded $H/P$ the threshold is $O((K+1)^{3/2}P)$. The certificate requires $O(K\log(K+2))$ bits. The verifier takes polynomial time in the combined lengths, without expanding repeated tiles.

[Theorem 1.2](vacancy-columns.pdf#page=2) gives a separate certificate bound using a test for short arithmetic relations between the tile sides. Its proof uses [the theorem for vertical cuts](phase-strands.md). The Fibonacci family in Section 6 forces every column residue to occur modulo one tile side. The clean verifier alone cannot handle that family. The general NP question remains open because $K$ itself can be exponential in the input length.

## Replay the checks

~~~sh
python3 -B audit_vacancy_columns.py
python3 -B audit_clean_columns.py
~~~

The [arithmetic audit](audit_vacancy_columns.py) tries all 1,024 ten-bit strings for each introductory example, checks the mod-two alternate records, compares the floor-sum test with 12,220 direct calculations, and checks packings of twelve Fibonacci examples. It also checks the local drawing of the three-column cluster.

The [geometric replay](audit_clean_columns.py) starts from 720 input and record pairs. It checks the same records after multiplying lengths by a large common divisor and adding discarded wall fractions in normalized units. It also replays all 171 accepted single-bit changes out of 2,160 attempts. The [joining algorithm](join_channels.py) checks all 4,713 joins in these 891 records. For 80 starting records the audit expands the entire board, including all 906,309 tiles. This optional small-board expansion checks the arithmetic verifier against physical positions.

The [source bundle](vacancy-columns-arxiv.tar.gz) contains only [the TeX file](vacancy-columns.tex). Extract it into an empty directory and run the following command three times with a current TeX installation supporting amsart, Latin Modern, mathtools, microtype and TikZ.

~~~sh
pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode vacancy-columns.tex
~~~
