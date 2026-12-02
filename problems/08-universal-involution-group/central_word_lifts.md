# A central complement in the tenth lower-central term

Let \(D=\gamma_{11}(G_4)\) be the finite residual and \(M=G_4/D\) the exact maximal finite image. The tenth lower-central term splits as
\[
\gamma_{10}(G_4)=D\times C_2^{12},
\]
where the second factor is central in \(G_4\) and maps isomorphically onto \(\gamma_{10}(M)\).

The [ordinary verifier](central_word_lifts.py) scans the 6,808 weight-at-most-ten canonical simple strings from the [fixed-word computation](fixed_word_lifts.md). For each surviving tree it checks commutation with all four marks. This proves 36 canonical words central. It also checks commutation with \(d\) for each of the 111 words already certified fixed by \(a,b,c\); 36 pass, with eight absent from the first list. All 44 words in the union have weight ten. The SHA-256 of the sorted digit strings, each followed by a newline, is `0a6f027fefa3b0164c89b6e68b63d398400dc927e9ceaa1d08230d69892eeac7`. The commutation tests use the [ordinary tree rules](weight-eleven.md).

The [finite calculation](central_word_lifts.g) evaluates these 44 words on all 24 permutations of the marks and computes image rank 12. The 36 directly certified words already give the full rank. It checks that the image group equals \(\gamma_{10}(M)\). Select twelve words with independent images, and write \(B\) for their subgroup in \(G_4\). All are central square-one words. This makes \(B\) elementary abelian, and independence in \(M\) gives \(B\cap D=1\). Since \(\gamma_{10}(G_4)\to\gamma_{10}(M)\) is onto with kernel \(D\), each element of \(\gamma_{10}(G_4)\) lies in \(DB\), and centrality gives the direct product.

The `--fixed` option can be omitted to reproduce the rank using only direct certificates. For the 44-word run, first generate the weight-ten fixed-word file using the commands in [the fixed lift calculation](fixed_word_lifts.md). With Python and GAP with ANUPQ, run the following.

```sh

PYTHONDONTWRITEBYTECODE=1 python3 central_word_lifts.py \
    --fixed /tmp/g4-fixed-simple-words10.g > /tmp/g4-central-simple.g
gap -q -b -T -K 768m -c \
    'CLFile:="/tmp/g4-central-simple.g";; Read("central_word_lifts.g"); ForceQuitGap(0);'
```


The 44-word run selects this basis in acquisition order.

```
1231421432
1231431423
1234313241
1241341324
1243414231
1423212431
1423242134
1424321342
1324232143
1323421432
1432343124
1434231243
```
