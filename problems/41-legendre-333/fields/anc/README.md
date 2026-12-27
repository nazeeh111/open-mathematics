# Sign words from projective lines

The first test allows one of the two length-333 words to be an
arbitrary Boolean function of three quadratic characters on the
projective line over the field of 1,997 elements. At each zero,
choose the output sign freely. A partner can have any form.

Both programs check **405,322,624 assignments** counted with labels.
Of these, 9,232,371 have sum one up to global negation, and 3,371,563
also have possible totals modulo three. Every remaining word has
a Fourier coefficient too large to admit a partner. This result
is confined to this construction.

## Run the checks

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

## Data format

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
