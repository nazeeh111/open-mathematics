# Complete bounded factor tests for two infinite binary words

Let `u = f^ω(0)`, where `f = (01,23,4,21,0)` lists the images of `0,1,2,3,4` in order. The two candidates are `h₁(u)` and `h₂(u)`, with

- `h₁ = (0000,1011,0011,1101,10)`.
- `h₂ = (0000,1101,1100,01,1011)`.

Both are infinite words because `f(0)` begins with `0` followed by a nonempty suffix and every image is nonempty.

The formula `ABCDADC.CDADCBA` has no occurrence with common fragment length at most 256 in either candidate. Every nonerasing substitution making the fragments occur would therefore have `2|A| + |B| + 2|C| + 2|D| ≥ 257`, where the bars denote image lengths.

## Why the cover is complete

Each source letter occurs in `u`, as seen in `f³(0) = 0123421`. A pair internal to a single source image occurs in `u = f(u)`. If `xy` occurs in `u`, then the last letter of `f(x)` followed by the first letter of `f(y)` also occurs in `u`. Starting with the internal pairs and closing under this boundary rule gives

```text
01 04 10 12 21 23 30 34 42
```

Conversely, every pair in `u` occurs in some `fⁿ(0)`. Induction on `n` shows that each such pair is either internal to a single source image or arises by applying the boundary rule to a pair in `fⁿ⁻¹(0)`. This proves that the displayed set is exact.

Write `u = fᵏ(u)` and then apply `h` to get a decomposition of `h(u)` into the nonempty blocks `h(fᵏ(x))`. If those blocks have minimum length `m`, every factor of length at most `m+1` meets at most two consecutive blocks. A factor meeting three would contain the entire middle block and at least one symbol from each outer block, requiring length at least `m+2`. Consequently, the nine words `h(fᵏ(xy))` for the source pairs `xy` cover every factor of length at most `m+1`. Every factor of a cover word actually occurs in `h(u)`, since its underlying source pair occurs in `u`.

At level `k=10`, the five block lengths are `700,430,268,430,434` and `700,432,266,430,434` respectively. The respective minima are 268 and 266.

## Reproduce

```sh
c++ -std=c++17 -O3 -Wall -Wextra cover.cpp -o /tmp/unsolved-factor-cover
/tmp/unsolved-factor-cover 1 256 | diff - candidate-1.txt
/tmp/unsolved-factor-cover 2 256 | diff - candidate-2.txt
```

For each length from 7 through the bound, the checker enumerates the distinct factors of that length and all positive length vectors of weight `2a+b+2c+2d`. It checks each factor as an image of `ABCDADC` by matching the repeated image blocks, then looks up the exact image of `CDADCBA` under the same substitution in the complete factor set. The two lookup positions may belong to different cover words. If a match exists, the checker reports the shortest fragment length, substitution, and locations in the pair blocks.

## Coding alignment

`python3 alignment.py | diff - alignment.txt` checks the full factor cover with offsets recorded relative to each original `h(x)` block. Every block has even length, so absolute parity calculated in a pair block agrees with the global parity. A factor of length 10 determines its starting parity in both candidates, and the first ten bits extend this conclusion to longer factors. The threshold is sharp because `111011000` and `000110111` occur at both parities in candidates 1 and 2 respectively.

For candidate 1, the first ten bits also determine the number of bits skipped from the start of the containing codeword. For candidate 2, the last ten bits determine the number of bits left in the containing codeword after the end of the factor.

Suppose an occurrence has `a,c,d ≥ 10`. The two copies of `A` in the first fragment start `a+b+c+d` bits apart, the copies of `C` start `c+2d+a` bits apart, and the copies of `D` start `d+a` bits apart. Each of those distances must be even by the parity test. It follows that all four image lengths have the same parity.
