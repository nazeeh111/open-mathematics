# Encoding and verification

The main proof uses the eleven words in [candidate.txt](candidate.txt). Each line is one source symbol’s 256-letter image, in order from 0 to 10. The upper checks can be run together with the lower proof using [verify.sh](../verify.sh).

[anchor.py](anchor.py) indexes literal window strings across all distinct ordered joins and checks phase and decoded symbol. [local.cpp](local.cpp) tries every pair covering the first uncovered position. Its interval maximum is computed from all disjoint matches and propagated from subintervals. [review/verify.cpp](review/verify.cpp) independently follows a left-to-right traversal with a list of opened pairs. The two pruning rules and the common-refinement argument are described in the [paper](../paper.pdf).

## Discovery

The search generated return words to the prefix 01234021, each of length 256. It tried letters in shuffled order, backed up at dead ends and retained each word that passed a bounded suffix test at both joins with every previously retained word. The cutoff during discovery was 56. The final proof checks the saved result through the larger derived cutoff of 180. Run from this directory with the same C++ standard library to reproduce the search order. The recorded run used Apple clang 21.0.0 (clang-2100.4.1.1) with libc++ on arm64. Different implementations of `std::shuffle` may give different streams.

```sh
mkdir -p ../.verify
c++ -O3 -std=c++17 search.cpp -o ../.verify/search
../.verify/search 256 56 20 957 01234021 > ../.verify/discovery.txt
cmp ../.verify/discovery.txt codewords.txt
head -11 codewords.txt | cmp - candidate.txt
```

## Alternative with an elementary source proof

All 20 generated words in [codewords.txt](codewords.txt) together pass a width-22 window check, with the second block decoded at phases 248–255. The [counting argument](../entropy/) constructs an infinite source on 20 letters in which equal length-t factors start at least 10t apart. Sampling length-22 windows gives r ≤ 256t + 21, and 9(256t + 21) < 2560t for every t ≥ 1. Thus any forbidden paired factor would have length at most 210. The following exhaustive replay covers every distinct adjacent pair and an additional ten letters beyond that cutoff.

```sh
python3 anchor.py codewords.txt
../.verify/local codewords.txt 220
```

Expected outputs include width 22 and 380 ordered block pairs passed. This version gives a second proof of upper existence using elementary counting in place of the eleven-letter source theorem.


## Seventeen-word construction used in the Lean formalization

[source17.txt](source17.txt) selects zero-based rows 0–10, 12, 15, 16, 17, 18 and 20 of the same seeded search continued to 21 accepted words. It has the same phase switch at 250 and the same length-180 cutoff as the eleven-word construction. It works with the elementary seventeen-letter source theorem, formalized in Lean (build not yet reproduced). The checker exhausts 272 distinct ordered joins.

```sh
../.verify/search 256 56 21 957 01234021 > ../.verify/first21.txt
python3 - <<'CHECK'
from pathlib import Path
words = Path('../.verify/first21.txt').read_text().splitlines()
indices = [*range(11), 12, 15, 16, 17, 18, 20]
assert [words[i] for i in indices] == Path('source17.txt').read_text().splitlines()
CHECK
```
