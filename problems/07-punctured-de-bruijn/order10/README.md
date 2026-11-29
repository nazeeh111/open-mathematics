# Complete order-ten check using the published class count

Gaal and Golomb exhaustively classified cyclic $(1023,511,255)$ difference
sets into ten classes under translations and multiplication by units.
We use their count as an external theorem. All other checks use Python 3.10+
integer arithmetic. Run `python3 classify.py` and compare with [results.txt](results.txt).
[Published classification](https://doi.org/10.1090/S0025-5718-00-01196-0).

A punctured word has 512 ones. With $D$ its 511 zero positions, at shift $t$
the Hamming distance is $2(511-|D\cap(D+t)|)$. Thus its signed correlation
is $1023-4(511-|D\cap(D+t)|)$ and equals $-1$ precisely for intersection 255.

The script produces ten representatives by finite-field arithmetic. The
classes are generated from powers of the relative trace to the 32-element
subfield, square classes of its logarithm, and the images of
$x\mapsto (x+1)^{57}+x^{57}$ with two output offsets. These formulas only
supply candidates. Their provenance or a theorem about the families is not
needed for completeness. Each representative has the correct weight and
correlations by direct bit counts at shifts 1–511. Opposite shifts have
equal correlation. Each is fixed by doubling indices. Any unit decimation
retains that normalization. A translation by $t$ between two such normalized
words would imply invariance under translation by $t$: applying doubling
changes the translate from $t$ to $2t$. An ideal word has full period,
so $t=0$. The script compares the orbits under all units, obtaining ten
disjoint orbits. The published class count now proves coverage.

The punctured condition is invariant under rotations but can change under
unit decimation. The script consequently checks *every distinct decimation*
in each orbit, 600 in total. For each surviving sequence its 1023 windows
give the entire feedback table. The outputs at the ten coordinate vectors
determine the only possible linear rule; the script tests that rule at every
nonzero vector. The 60 survivors all pass. This proves the order-ten implication
conditional only on the published exhaustive classification and correctness
of these finite computations. The classification itself has not been rerun.
