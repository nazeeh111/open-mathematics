# Finite binary search

The formula is `ABCDADC.CDADCBA`. Its two fragments can occur at any positions, including overlapping positions, and must use the same nonempty images of all four variables.

The word in [witness.txt](witness.txt) avoids the formula and has length 256. It follows that a finite binary unavoidability proof based on exhausting words of one length would have to reach at least length 257. This finite witness gives no infinite binary avoider.

The counts in [counts.txt](counts.txt) enumerate all avoiding words of each length through 24, with the first bit fixed to 0 by complementation symmetry. There are 892,392 at length 24, or 1,784,784 without identifying complements. The empty word contributes one at length 0.

## Reproduce

A C++17 compiler can rebuild the search. Python 3 suffices to check the witness independently.

```sh
c++ -std=c++17 -O3 search.cpp -o /tmp/unsolved-formula-search
/tmp/unsolved-formula-search 24 24 | diff - counts.txt
/tmp/unsolved-formula-search 256 256 --witness | diff - witness.txt
python3 verify.py "$(cat witness.txt)"
```

The first argument bounds the lengths of the two instantiated fragments and the second bounds the length of the candidate word. Both fragments have length `2a + b + 2c + 2d` for positive image lengths `a,b,c,d`. Setting the first argument at least as high as the second makes the search exhaustive over all substitutions that can occur in those words.

The C++ search extends avoiding prefixes. Any first occurrence created by extending a prefix must have one fragment ending at the appended bit. The implementation checks both fragments as suffixes, tries every positive length vector of the appropriate weight, and, when the repeated variable blocks agree, checks for the other fragment at every valid starting position using the same images. It rejects the extension if that counterpart appears.

The Python verifier starts with a decomposition of an occurrence of the common stem `CDADC` and looks to its left for `AB`. It then uses a direct substring search for `CDADCBA` with those images. This enumerates every possible placement and substitution for the first fragment without reusing the C++ suffix test or imposing a maximum image length.
