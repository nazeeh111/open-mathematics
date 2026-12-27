# Sign words from two finite fields

## Projective lines over the field of 1,997 elements

The first test allows one of the two length-333 words to be an
arbitrary Boolean function of three quadratic characters on the
projective line over the field of 1,997 elements. At each zero,
choose the output sign freely. A partner can have any form.

Both programs check **405,322,624 assignments** counted with labels.
Of these, 9,232,371 have sum one up to global negation, and 3,371,563
also have possible totals modulo three. Every remaining word has
a Fourier coefficient too large to admit a partner. This result
is confined to this construction.

### Run the checks

Use Python 3.10 or newer. The sample and complete runs also use
a C++17 compiler, selected by setting `CXX` if needed.

```sh
python3 -B lines.py
python3 -B lines.py --sample --cache /path/to/cache
python3 -B lines.py --full --cache /path/to/cache
```

The first command compares the two character tables at all
1,998 by 333 entries. It also verifies the orbit counts, the
histograms by first failed frequency and their checksums.
The sample includes two nonempty ranges and a range where no
coefficient triple is canonical. Both programs must pass the
word in `control.txt` through their Fourier filters and reject
a word with 166 consecutive negative signs at frequency one.
The control comes from the first case of the circle search in
the earlier study. A single word passing the filter does not
supply a Legendre pair.

Only the full run enumerates every function and every exceptional
sign again. A cache marker requires agreement with the full
output for that program and range. It includes the executable,
cosine table, input and expected output in its checksum.
Choose an empty directory to replay everything.

### Data format

In `lines.json` each of the 120 entries specifies a first exponent
from 0 to 5 by its group of 20 consecutive records. Within that
group the second exponent lies in the interval starting at 100
times the record number, counted from zero, and ending just before
the next multiple of 100 or 1,998. The exponents are strictly
increasing. For each range the first twelve counters give

1. four counts of representative triples by the number of zeros
2. the corresponding four sums of orbit sizes
3. truth tables with exceptional signs, assignments with the right
   sum, assignments with admissible three-class totals and survivors
   of the Fourier test.

The next two arrays count the first frequency to fail, indexed
by frequencies 1 through 166. The programs visit them in different
orders. The last two fields are SHA-256 values of the complete
text outputs. In the repository, `exact.py` reads the common
cosine table from the parent study. In an extracted source archive
it uses the accompanying copy.

## Sign changes on the circle over the field of 1,331 elements

Start with the character of a quadratic polynomial on the circle.
Fill each zero with either sign. The search tries one to five more
sign changes away from the zeros. A proposed word is rejected when
its totals in the three classes cannot be completed by a partner
or one of its Fourier coefficients is too large. No form of partner
is assumed.

The earlier study treats zero changes. The new test uses two choices
of normalized coefficient, two different generators of the same
subgroup and two ways to bound the effect of sign changes. The
scripts need Python 3.11 or newer with assertions enabled. Sample
and full searches compile the C++17 code.

```sh
python3 -B changes.py
python3 -B changes.py --sample --cache /path/to/cache
python3 -B changes.py --side 1 --jobs 0 12 --cache /path/to/cache
python3 -B changes.py --full --workers 2 --cache /path/to/cache
```

The first command checks the complete lists of intervals, including
both endpoints, totals and file digests. Each other command first
tests the corresponding programs at ten words with a known neighbor
that must pass their filters. These controls include both overall
signs at distances one through five. They can take longer than a
small sample. The sample then checks the first, middle and final
intervals. The jobs option accepts zero-based interval numbers in
the list for the selected program. Only the full option searches
all intervals again. A fresh directory forces a complete replay.
To resume after an interruption, repeat the same command using
the same directory. A saved interval is reused only when the
executable, the trigonometric table and the expected record match
its checksum. Any word reported by the search is saved for inspection.

### Reading the counts

The two files `changes.txt` and `check_changes.txt` have 4,630
and 4,616 lines. Each line records the following eleven integers.

1. The start and end indices of a range of nonconstant coefficients
   after normalization, including the start and excluding the end.
2. The number of polynomial classes in the range after including
   the constant term, then the five counts according to the number
   of zeros, from zero through four.
3. The number of fillings within five changes of permissible totals,
   the number also passing the initial Fourier test with five changes
   allowed, and the number of successful sets of one to five changes.

The two catalogs use different orderings. Compare their full totals.
Both give 1,572,262,428 classes and 945,746,722 fillings within reach
of the totals. The initial Fourier tests keep 12,742,100 and 12,750,085
fillings. The difference comes from two safe error allowances. Neither
search produces a successful set of changes. The counts include
multiplicities of the words represented. They do not count distinct
binary words or decide existence outside these families.

## Linking the records to the source

The `provenance.json` file gives the SHA-256 values of the C++ sources,
the original local executables, the normalized cosine input, the local
search journals and the published tables. The original executable and
journal values identify the production runs. A new compiler can produce
different executable bytes. Replay compares the mathematical outputs.
For the change search the file also lists the 15 and 5 pilot ranges
checked again with the distributed implementations. The ten positive
tests per implementation use the signs in `control.txt`.
