# The 210 shortest words

A word avoids state 0 if **no starting state** ends there. The [original transition table](../resolution/dfa.json.gz) has 20,481 starts. Its shortest avoiding words have **45,863 letters**. All [210 shortest words](shortest.txt) can be replayed directly.

[Read the nine-page preprint](avoidance.pdf) · [LaTeX](avoidance.tex) · [Source archive](avoidance-arxiv.zip) · [Finite counts](counts.txt)

## Try a word

In this directory, use Python 3.10 or later. The default example uses the stored table and needs only the standard library.

```sh
python3 -IB word.py
```

```text
Clock runs (each followed by a) 0 9200 1 9183 2 9151 3 9098 9216
20,481 starts, 45,863 letters, 7 final states
Avoids 0. Final image 1 277 305 505 509 511 10241
```

An integer *t* stands for *t* clocks `b` followed by one gate `a`. The first zero means a gate on its own. The final image contains seven states, so this word does not reset the automaton.

Try deleting one clock from the next-to-last run.

```sh
python3 -IB word.py 0 9200 1 9183 2 9151 3 9097 9216
```

This word sends start **32** to state **0**. The exit status is 1. Successful avoidance exits 0 and an invalid request exits 2. Add `--json` for the image and the failing start. The interface describes words ending at a gate. A trailing run of clocks cannot change whether 0 is present.

## Separate the claims

| Automaton | Lower bound | Explicit upper | Evidence |
| --- | ---: | ---: | --- |
| Original, 20,481 states | 45,863 | 45,863 | Computer-assisted exclusion and direct replay of all shortest words |
| Written example, 4,033 states | 8,074 | 8,975 | Counting the inverse images of the read boundaries, without a search |
| Smaller example, 2,305 states | 4,618 | 5,135 | Exhaustive rotation test through four expensive blocks |

The new written construction works at **every sufficiently large state count**. Its avoidance distance divided by *n* log₂ *n* tends to 1/4. The [previous paper](../paper.pdf) and its [Lean 4.19.0 proof](../resolution/lean/) remain unchanged. Lean proves the 43,531 lower bound and the original disproof. The improved estimates and enumerations here have separate evidence. These are unrefereed results. They do not settle the best universal constant or the smallest counterexample.

```sh
python3 -IB word.py --case small
python3 -IB word.py --case written --table > written.json
python3 -IB word.py --size 5000
python3 -IB word.py --size 1000000000 --parameters
```

`--size N` uses the uniform family in the proof of Theorem 1 for *N* ≥ 49. It can give different rows from a named example of the same order. The lower estimate need not exceed 2*N*−2 at small orders. Use `--parameters` to see the bounds without allocating a table. Explicit rows take linear space and the replay builds a clock-power table with O(*N* log *N*) entries. Each extra state copies an outer anchor, with both letters respecting the projection and no new preimage of the target under that projection.

## Reproduce the finite proof

```sh
python3 -IB word.py --catalog
python3 -IB reproduce.py --scalar
```

The first command checks the table digest, compares all 40,962 entries to the construction, then replays the 210 distinct exponent lists. That establishes existence. The second also builds the C++17 programs in temporary storage and checks the exclusion and both sorted word lists. Choose a compiler with `--compiler clang++`. Omit `--scalar` for a shorter run. No network, Python packages or numerical solver are needed.

1. [check.py](check.py) uses literal letter lookups for the worked words. It exercises connectivity, reset, both sides of a clock wrap, copied-state projections, changed inputs and malformed requests. A separate reverse calculation tests all single-letter deletions of the 210 words. Deleting any clock in a given run has the same effect. The 1,890 gate and 1,680 nonempty-run checks all restored a path to 0.
2. [small.cpp](small.cpp) tests the common outer subset and 266,342,400 schedules, with all 16 final rotations represented together. The result concerns the 2,305-state example only.
3. [search.cpp](search.cpp) applies the interval bounds in Section 6. It visits 243,731,273 suffixes before the finer tests. Only 210,402 remain. It tries all possible first rotations and every eligible tail length. No shorter word passes.
4. [scalar.cpp](scalar.cpp) uses the same mathematical reduction. It scans the histories one step at a time and follows individual anchors. It checks the minimum eligible tail, then tests whether one more position could improve a passing word. Any longer tail would include that position.

Both searches stop on a failed pruning condition. [shortest.txt](shortest.txt) is sorted as ASCII, one list per line. The two implementations share the proof obligations in the paper. Agreement between the programs cannot replace that argument.

To rebuild the preprint, extract `avoidance-arxiv.zip` into an empty directory and run `tectonic avoidance.tex` or two passes of `pdflatex avoidance.tex` with the AMS classes available. The source includes the bibliography.
