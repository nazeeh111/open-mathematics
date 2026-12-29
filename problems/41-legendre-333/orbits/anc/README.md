# Four rotating templates at length 333

The unrestricted Legendre-pair problem is open. These programs test
a condition on **one** word. Read the 333 signs as nine rows and 37
columns. In columns of the form `2^i 16^h mod 37`, ask whether moving
from `h` to `h+1` rotates the nine signs by a fixed number of rows.
The four values of `i` can have different rotation rates. Column zero
is free. There is no assumption on the other word.

The calculations give three conclusions.

* Under the stated rotations on the signs, every possible first word
  fails a necessary bound. The verification lifts the two remaining
  normalized first arrays separately.
* If only the triple sums rotate, one projected pair survives up to
  equivalence. We test both signs with common multiplier 10. We also
  recover that multiplier on the second word whenever its lag totals
  have the symmetry. This rules out a nonidentity multiplier on the
  first word. It leaves open lifts in which that word has no multiplier.
* If the triple sums rotate, a larger sign test allows a separate
  fixed permutation of all nine rows on each cycle. The permutation
  need not respect the triples. A full search excludes these words
  too. The two algorithms agree on 35,735,681,088 first words after
  normalization and screening by row sums. None survives the Fourier
  bounds. This test treats the cases where at least one cycle of
  signs has period nine. When all periods divide three, multiplier
  10 has already been excluded on that word.

## Run the checks

Use Python 3.10 or later, a C++17 compiler (GCC or Clang) and enabled
assertions. Run from this directory. The default commands have different
scopes, described below.

```sh
python3 -B projection.py --check
python3 -B rotations.py
python3 -B signs.py --examples
python3 -B permutations.py
```

The first command regenerates all 27,033 short arrays in two ways. It
checks both integer calculations of the norm for every correlation
class, verifies the prime certificates, derives all 13,683 partner
inputs, checks the recorded counts and reruns the two partner searches
on the range with the unique match. The second checks the individual
stabilizers and all 531,440 nonzero choices in the symmetry test.
The third reconstructs the 196 pairs of row sums and all the terminal
sign pairs, compares two exact counts at each lag, and reruns both
sign searches on list 7. The examples printed are **rejections**.
The fourth command reconstructs the 907 possible first row profiles
and runs both permutation checks on the initial 243 choices.

To repeat **all** enumerations run the following. The full commands
include those checks. The optional cache stores per-range results and
survives interruption. Point it at an empty or trusted local directory.
Without the variable, each command uses temporary storage. Change
`CXX` to select the compiler. Use a fresh cache after changing toolchains.

```sh
export TEMPLATE_CACHE="$PWD/../template-cache"
python3 -B projection.py --full --workers 2
python3 -B rotations.py --full
python3 -B signs.py --full --workers 2
python3 -B permutations.py --full --workers 2
```

Use `projection.py --part 0 206` to replay just those partner ranges
among the 214 ranges numbered 0 to 213. Use `signs.py --jobs 7 14` to
replay only those sign lists among 0 to 93. Use `signs.py --check` for
all the stored sign rejections with no compilation. Use
`permutations.py --rows` for just the row profiles and
`permutations.py --part 0 20` for selected ranges among 0 to 20.
The common-action program compares
the two ordered screen lists by SHA-256. Every terminal sign pair is
reconstructed from the actual list indices and signs. The hash alone
does not certify a negative search.

## Two ways to generate the same signs

The first permutation test tries every permutation of nine rows.
The other reads the signs in one row as a string around the cycle.
It constructs the strings either from all nine shifts of one string
of period nine, or from three columns whose rows are closed under
rotation with multiplicity. It checks that the prescribed triple
sums hold. For the last symmetry the two programs use different
cycles when both cycles have period nine. They also compute their
Fourier tests in different integer coordinates.

## Read the data

The projected words have length 111. A digit from 0 to 3 encodes
twice that digit minus three. Within each array the index is the original
position reduced modulo 111. Its residues modulo 3 and 37 specify the
row and column. Full words use the original positions from 0 to 332.

| File | Contents |
|---|---|
| `small.txt` | Earlier length-37 census for comparison with the direct energy-613 calculation in `margins.cpp`. |
| `ledger.json` | One first array per correlation class, norm (−1 flags a negative norm), test, arithmetic evidence and number of partner inputs. |
| `primes.json` | Prime, witness and list of prime factors of its predecessor, in proof order. |
| `counts.json` | By ledger index, one count vector per choice of the second margin, totals and central column, in the order given by `partner_tasks`. |
| `pairs.json` | The projected pair and 94 lists. The pair stores the **second** array first since it gives the shorter enumeration. |
| `ranges.json` | One row per permutation range. Counts are in the order of the three cases in the paper, with period nine on the cycle of 8 only, on the cycle of 4 only, or on both. |
| `signs.json` | Input digest and one record per list. Each record gives the screen digest, three block lengths, visit and retention counts, and outputs of the two partner tests. |

The labels `fixed`, `c`, `d`, `e`, `f` and `p31` in the ledger record how
the second projection is forced to be invariant under multiplication
by 10 on the columns. The first two characters take values modulo 37,
the next two modulo 19. The last label handles a residue field of
degree four separately. The count vectors give the required number of
noncentral letters of magnitude three on representatives, both matrix
ranks, the number of first solutions admitting a second solution, the
number of combined assignments, the number with legal columns, those
with the required magnitude count, the integer completions with the
correct totals, the number passing the root test, the number with all
correlations, and the number of first solutions before the second test.

Each line headed `hit` in the second sign search gives the list and
partner indices, three block indices for the second word, the first
word written in signs, then a lag and a correlation value. A pair of
zeros in these last positions marks a failed row total. For example,
list 14, partner 2 gives the right values at lags 1 through 4, then
10 at lag 5. The 13 exact-margin pairs fail first at lags 1, 2 or 5.

The common-multiplier sign programs and the small census come from
the earlier length-333 study *Multiplier descent and the limits of
compression for Legendre pairs of length 333*. The programs here use
both signs of each offset without imposing a column reflection. This
directory is self-contained for computational replay.
