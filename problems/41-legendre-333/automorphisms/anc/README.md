# Checking the arithmetic

Use Python 3.10 or later with assertions enabled and a C++17 compiler.
Run `python3 -B check.py` from this directory. Set `CXX` to a compiler
path if needed. The temporary build is removed on exit. The run uses
integer arithmetic and no network connection.

- `norms.py` checks the two six-variable norm equations modulo 1999
  and independently by multiplying basis elements over the integers.
  It can also be run separately.
- `check.py` checks the color multiplicities, group divisibilities,
  and subblock counts. It decodes the signs, reconstructs the three
  order-668 arrays and checks all row inner products.
- `blocks.cpp` checks products of up to four rows taken from one
  column of blocks. Its output gives the block length, number of
  rows, number of trials, minimum distance to a sign constant on
  each coset, and the number of flagged four-row products at 164.
- For the specific matrices, `check.py` independently lists the
  near-constant four-row products. The option `--short` omits only
  these three extra comparisons. The full counts should be 1, 1 and
  187. The last includes 164 sets of core rows, 14 sets of border
  rows with eight exceptions, and nine sets with four exceptions.

The data in `blocks.txt` are the two sets of four generators and
the two lines of frame data from [Table A2](https://hexagonmath.org/pdf/2611.00637v1#page=25)
of *Hadamard matrices of orders 668, 716, 892, 1132, 1244, 1388,
1436, 1676, 1772, 1916, 1948 and 1964* by Claude, contributed by
E. Hasani, A. Nellore and R. Ward. The two width-four conventions
are described in Section 6 of that paper.

These computations address the symmetry criterion and the specified
bordered constructions. They do not decide existence of a length-333
Legendre pair.
