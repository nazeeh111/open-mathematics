# Finding weak row sets and unequal determinants

At the minimum measurement count, a single weak block of rows certifies how hard two signals can be to distinguish up to sign. These programs find and check such blocks without listing every possible block. They also build designs when only certain sets of retained rows matter.

The exponential Balan–Wang conjecture for **arbitrary deterministic designs remains open**. The [paper](../spread.pdf) proves a search guarantee of order $m^{-2}$ for a uniformly random starting set and a different, deterministic guarantee on the ratio of two volumes. The [stronger universal power bound](../gain.pdf) remains the best bound on $\omega$ in this study.

Use Python 3.11 or later. The programs here use only the standard library. Run commands from the study directory containing `spread/`, or from `anc/` after extracting the source archive. In the latter case the paper source is one directory up.

## Verify a weak block in dimension 64

```sh
python3 -B -O spread/proof.py spread/stress/power-64.json spread/stress/power-64-92511-0.json --digits 14
```

The result includes **$\omega \le 0.00000000067315$** on this one design. There are more than $10^{37}$ square blocks. Checking the witness only requires the original rows and a few vectors. For the full-spark guarantee, row $i$ comes from the centered residues of $1,i,\ldots,i^{63}$ modulo the prime 65537, with $1\le i\le127$. Every maximal minor reduces to a nonzero Vandermonde product. The script [check_tables.py](check_tables.py) also checks the supplied rows against that construction.

## Search a supplied design

```sh
python3 -B -O spread/core.py orbits/unit/free-4.json .runs/fixed --core 0 1
python3 -B -O spread/proof.py orbits/unit/free-4.json .runs/fixed/trial-000000.json --signals
python3 -B -O spread/core.py orbits/unit/random-7.json .runs/sample --seed 411 --count 3
python3 -B -O spread/core.py orbits/unit/random-7.json .runs/sample --seed 411 --count 8
```

Use a JSON object with `rows`, a list of nonzero integer rows of equal length. All labels start at zero. Only the rows are used. The default divides each row by its length. To keep unequal row lengths, pass `--scale raw` to both generator and reader. It divides the whole matrix by the largest row length. For rational inputs clear all denominators using **one** common multiplier to preserve the raw convention.

The input to [core.py](core.py) has $m\ge2$ columns and $2m-1$ rows. Full spark is a hypothesis. The algorithm keeps $m-2$ rows, called the core. It projects the others into their common perpendicular plane, then checks the $m+1$ neighboring pairs in cyclic order. For each pair it tests two perpendicular directions. On the first example the best certified response is below 0.187398. Solving once more for a test signal gives a quotient below 0.184591. The true minimum lies between 0.1845248155 and 0.1845248156 by exhaustive verification.

Omit `--core` and `--seed` for a fresh uniform draw. A fixed seed provides replay, with separate draws indexed from zero. A chosen core is a deterministic test. The probability bound in the paper applies to genuinely uniform draws. Reuse the same directory and settings with a larger `--count` to extend a run. Existing trials are recomputed and verified. Unrelated files in a new run directory are rejected. Unfinished temporary files from a previous interrupted publication are ignored. Use a fresh directory for a different design, scaling or seed. Keep completed files when transferring a run.

The [reader](proof.py) computes the squared test quotient using exact integer and rational operations. It checks the plane and cyclic neighbor signs independently, solves on the reported block, and verifies a pair of signals. For an angular certificate `probe` is the reciprocal of the normalized inverse response, `ray` is the measured ratio on the reported direction, and `omega` is the certified upper limit on the true minimum. With `--signals` it prints two vectors as hexadecimal integers. Their amplitude distance divided by their Euclidean distance up to sign equals `ray` before outward rounding. Values below a display unit may need more decimal places.

## Find two volumes far apart

```sh
mkdir -p .runs
python3 -B -O spread/separate.py orbits/unit/random-7.json .runs/volumes.json
python3 -B -O spread/proof.py orbits/unit/random-7.json .runs/volumes.json
python3 -B -O spread/proof.py orbits/unit/random-7.json spread/records/random-7.json
```

The input to [separate.py](separate.py) may have any $n>m\ge2$ with full spark. Its overall guarantee is for $m/n$ bounded away from zero and one. It makes tentative decisions about rows, groups completions by a count, and rounds the largest and smallest class averages in opposite directions. The squared-weight choices, projections, rounded comparisons and class totals use integers. The algorithm is polynomial in bit complexity. Large weights can still make it expensive.

The [16 saved records](records/) give pairs checked from the rows. `rounded` is the ratio from class rounding. `extremes` is the ratio after up to two more improving swaps from each end. `exchange` compares two specific blocks differing in one row. It can exceed the gap in the separately retained pair. The last two searches are heuristics. Use `--moves 0` to skip additional improving steps. For any one exchange, the reciprocal ratio bounds $\omega$ from above when the row cap is one. The reader takes the better of this bound and the test signal. At $2m-1$ rows, the signals it prints always refer to the direct test.

## Build a design for specified blocks

```sh
mkdir -p .runs
python3 -B -O spread/lists.py spread/examples/cycle-5.json .runs/design.json --resolution 4
python3 -B -O spread/check_list.py spread/examples/cycle-5.json .runs/design.json --resolution 4
python3 -B -O spread/list_examples.py --rebuild
```

A request has `n`, `m` and `blocks`. Here $n>m\ge2$ and each block is an increasing list of $m$ distinct row labels. Supply a nonempty list without repeats. The default fast algorithm guarantees a listed minimum greater than $1/(16s)$ for $s$ blocks. With integer `--resolution r` at least two, the guarantee exceeds $(1-1/r)\sin(\pi/(2s))$. A larger $r$ raises the guaranteed floor and may take longer. The attained value need not be monotone. [The verifier](check_list.py) checks full spark by reducing the rows modulo a prime, proves the bound by rational comparisons and encloses the minimum on the prescribed list. A triple `[lo,hi,den]` means $(\mathrm{lo}/\mathrm{den},\mathrm{hi}/\mathrm{den}]$.

**Use the common row cap for these designs.** If feeding the generated rows to either search, pass `--scale raw`. In the dimension-nine example all 17 protected blocks have least singular value above 0.0382805187. One omitted block has value at most 0.0000029695. A guarantee restricted to some possible erasure patterns can give a misleading picture of phase retrieval.

## Reproduce the tables

```sh
python3 -B -O -m unittest discover -s spread
python3 -B -O spread/bench.py --compare
python3 -B -O spread/population.py
python3 -B -O spread/audit.py
python3 -B -O spread/check_tables.py
python3 -B -O spread/list_examples.py
python3 -B -O spread/large.py .runs/large
```

- [witnesses.csv](witnesses.csv) contains verified ratios and upper witnesses. Add `--rebuild --output .runs/rebuilt` to `bench.py` to regenerate the 16 records. The exact maximum flags use exhaustive search through dimension seven only. Unchecked flags are blank.
- [limits.csv](limits.csv) gives proposed endpoints and maximizing-error blocks. [population.py](population.py) proves the endpoints from all 8,281 blocks, then compares 6,128 starting sets across thirteen fixed arrays. [population.csv](population.csv) records how many trials find a block within twice the worst score. `probe_hits` counts successful upper tests, while `pair_hits` counts the existence of a qualifying pair in the cyclic list. The baseline percentage comes from sampling the same number of distinct blocks without replacement. Its probability is rounded down in parts per million. `probe_rms_1e10_ceiling` is an upper bound in units of $10^{-10}$.
- [audit.py](audit.py) repeats the small-design comparisons using independent elimination, all inverse columns and determinant signs instead of slopes. In the archive, `check_tables.py` reads `../spread.tex` from the directory above `anc`. The [larger examples](large.csv) use three fixed draws per size. A previous result in the run directory must agree with a newly generated one. The script does not exhaust all subsets at these sizes.
- [Search.lean](Search.lean) checks fifteen finite components of the proofs. In a checkout use `python3 -B -O replay.py lean`. In the extracted source run `lake build` from `anc/lean/` and then `lake env lean ../spread/Search.lean`. The pinned Lake dependencies and Lean 4.19.0 are required. The projection, asymptotic and trigonometric arguments are written proofs.

A weak block or a pair of volumes can be checked without reproducing the path that found it. Neither is a global lower guarantee. No physical sensor measurements are used.
