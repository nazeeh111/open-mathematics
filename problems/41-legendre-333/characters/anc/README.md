# Two order-three actions on the signs

These files test signs at length 333. They assume two specific column
sums at length 37 and a common multiplier of 121 or 211. They do not
test all possible sign pairs.

## What is covered

* `profiles.py` checks the 25 representatives from the earlier projected
  census and regenerates 12 ordered pairs of row totals per representative.
  The inputs are in `inputs.json`. The two older exclusions imported in
  `previous.json` account for two of the 300 cases. The remaining 298
  are arranged into 174 lists with 274 different tests per action,
  partitioned into 3,758 rectangles across both actions.
* `paley_graph.cpp` and `graph_phase.hpp` place the signs of a first word,
  bound its Fourier coefficients using a grid, then solve equations on
  the negative positions of its partner.
* `check_graph.cpp` and `check_graph.hpp` instead place the exceptional
  sign of each mixed triple, apply half-plane bounds and expand the sign
  equations in the field with three elements. Both programs use the same
  final integer test. The two implementations can be run separately.
* `cosines.py` proves the error bounds on the trigonometric table using
  rational arithmetic. The search itself uses integers.

The source of the 25 representatives, the older exclusions and the
proof of their scope are in *Multiplier descent and the limits of
compression for Legendre pairs of length 333*, [paper](https://github.com/nazeeh111/open-mathematics/blob/20b92d3fdc5d0db145671b23ddc9a14172de5818/problems/41-legendre-333/paper.pdf).
Regenerating that earlier census is a separate calculation.

## Quick checks

Use Python 3.11 or later with assertions enabled. For the sign programs
use a C++17 compiler with the GCC or Clang bit operations. From this
directory run

```sh
python3 -B profiles.py
python3 -B graphs.py --smoke
```

The second command compares five small rectangles in both algorithms
and in a version that skips the preliminary geometric screen and directly
enumerates the free variables in the partner systems. The total number of
first words in this check is 988,140. It tests the implementations on real
inputs. A sample cannot certify an exhaustive exclusion.

## All recorded pairs and full search

Every range has one line of JSON in `matches.txt`. The searches
agree on 266,655 records over 3,758 ranges. Both sums equal one
and the 332 combined correlations are congruent to −2 modulo 12.
Of these pairs, 95,166 also have the exact totals at length nine.
Among these 95,166 representatives, the smallest number of failed
shifts is 126.

```sh
python3 -B graphs.py --pair 2893 267
python3 -B graphs.py
export GRAPH_CACHE=/path/to/cache
python3 -B graphs.py --jobs 607 2512 --workers 2
python3 -B graphs.py --full --workers 2
```

The first command prints a pair with 126 failures and all its
integer correlations, starting with shift zero. The two indices
count from zero. The second command decodes all recorded signs
and checks every lag by both negative-support intersections and
positive-support polynomial multiplication. It verifies each
pair's location in the first-word list and its projections.
The jobs option repeats two actual rectangles with both search
programs. For a full replay omit the job numbers and use
`--full`. This is the costly step that checks completeness.
It covers 27,248,612,656,752 first-word choices across the lists.
Use a writable directory for the cache and rerun the same command
to resume. Starting with a new directory forces a fresh run.

Each line of `matches.txt` has three parts.

1. The ten counts and identifiers are the interval index, action,
   number of partner variables, number of distinct targets, first
   words, retained words, two checksums of the retained list,
   modular matches and matches with exact short totals.
2. Each pair of integers encodes the two words. Read a base-three
   digit for each noncentral mixed triple representative in order
   of row class and then exponent, starting at the most significant
   digit. Pad with leading zeros. A digit gives the depth of the
   minority sign. The action determines the other two triples.
3. The audit records the lag of the first failure for pairs with
   exact totals, two example indices when available and a digest
   of all combined correlations. The entry at zero counts all
   modular matches. The two orderings of examples minimize the
   failure count and the sum of squared errors divided by 144,
   respectively. The tag `1` means multiplier 121. The tag `2`
   means multiplier 232, which generates the same group as 211.

The two checksums and the digests help compare implementations.
No candidate is removed on the basis of a hash collision.
