# Pure binary morphism screen

Every pure fixed point generated from a letter by a nonerasing binary
endomorphism whose image lengths are at most 10 contains
`ABCDADC.CDADCBA`. The exhaustive computation covers unequal image
lengths as well as uniform morphisms.

Rename the starting letter to `0`. Its image must begin with `0` and contain
at least two letters for iteration from a single letter to grow. The other
letter's image can be any nonempty binary word. This gives
`2^(len0 - 1) * 2^len1` choices for each reported length pair. Because each
endomorphism is nonerasing and its image of `0` begins with `0`, the
iterates from `0` form nested prefixes. Thus each verified occurrence in
an iterate is an occurrence in the limit.

| First successful screen | Excluded morphisms |
| --- | ---: |
| All four images of length 1 in the first 64 symbols | 1,538,302 |
| All four images of length at most 2 in the first 64 symbols | 469,518 |
| All four images of length at most 6 in the first 384 symbols | 83,192 |
| Total | 2,091,012 |
| Survivors | 0 |

Each exclusion is checked by substituting the four nonempty images into the
literal fragments and searching for both results in the generated prefix.
The enumeration is implemented in [scan.cpp](scan.cpp), which reuses the
bounded witness scanner in [candidates/screen.cpp](../candidates/screen.cpp).
The result only concerns pure fixed points in the stated bounded family.

Run from this directory with a C++17 compiler.

```sh
c++ -std=c++17 -O3 -Wno-return-type scan.cpp -o scan
./scan | diff - counts.txt
```
