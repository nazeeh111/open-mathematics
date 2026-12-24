# Nine independent inputs through three layers

Take any 18-wire sorting network with a perfect first matching.
If nine inputs can pass through the first three layers without meeting,
with the other nine set to binary constants, **the minimum depth is 11**.
[The attaining network](nine.txt) routes inputs 4 through 12 by fixing
inputs 1 through 3 low and 13 through 18 high. It sorts all 262,144
binary inputs in 11 layers with 90 comparisons. It also shows that the
[restriction after four layers](../) does not imply this one.

From the problem directory or the extracted replay archive run

```sh
python3 -B routing/third/replay.py
```

This requires Python 3.10 or later with the standard library, including
`lzma`, and a C++17 compiler (`c++` or the executable named by `CXX`).
It uses [the scalar checker](../../check.py) and six files from the
[earlier enumeration](../../encounters/). No catalogue assumption,
comparison limit, time budget or external solver enters this replay.

For a fast test on a complete first row followed by two more rows,
supply the even width and the one-based file to [formula.py](formula.py).

```sh
python3 -B routing/third/formula.py 18 routing/third/nine.txt
python3 -B routing/third/formula.py 18 routing/example.txt
```

The first command finds a routing and the second does not. The 2-SAT
formula uses one binary choice per initial comparison. [attain.py](attain.py)
checks the positive construction, the 512 settings of its free positions
and the separation of the two classes. [replay.py](replay.py) compares
the formula with direct propagation on 46,608 choices at widths four
and six and on additional schedules at widths eight through eighteen.

## Exclusion certificate

Two different programs from the earlier work enumerate the timed
active circuits of depth seven on the nine middle wires. The lists
must agree for each of the 300 openings. [produce.cpp](produce.cpp)
regenerates [the compressed ledger](losses.xz) from the 7,836 resulting
circuits. The Python checker independently derives all the groups
of contacts which need entries and checks the contents.

* [profiles.py](profiles.py) follows a lost bit forward through the
  remaining centre using the earlier `forward.py`. It derives 1,058,500
  signed routes with their labels. When changes to distinct fixed
  inputs reach the same position they may have different labels. The
  program forms unions of their marks. It retains 104,764 distinct
  signed lists by circuit and checks per-slot and terminal capacities,
  pairwise compatibility and coverage of the nine origins.
* Only 128 circuits have any remaining case. The 3,766 multisets have
  six, seven, eight or nine members, with counts 56, 1,402, 978 and
  1,330. Equal routes at distinct positions count separately.
* [checkloss.py](checkloss.py) checks 15,246 obstructions. For each
  one it starts at the designated word and propagates every reachable
  word, allowing optional comparisons and losses at unreserved positions.
  A position reserved by a mark can lose a bit on its own side, and
  cannot do so on the other side. The named sorted output must be
  unreachable. The checker then enumerates assignments of first
  partners and remaining contacts. Every assignment violates a
  capacity, a coverage condition or one of the checked obstructions.

### Ledger format

After XZ decompression each line has the form
`index route ... route / obstruction ...`. Indices are zero-based
in opening order, with active suffixes sorted lexicographically within
an opening. A route consists of a sign (0 for left, 1 for right) and
seven characters. Each character is a zero-based centre position or
a hyphen for no mark at that time. A route can occur more than once
in a multiset. The obstruction list may be empty. Each decimal integer
is $1024j+512s+x$ with sign $s$, token set $x$ in the nine physical
positions and requested loss $j$. A token is a one for sign 1 and
a zero for sign 0. The bit of value 1 denotes the first position.
A valid obstruction rules out simultaneous activation of at least
$j$ eligible groups of that sign by testing exactly $j$ of them.

The accompanying paper proves the reductions. The two programs
generate and check the witnesses in opposite directions. Their
agreement is a computational audit, with no claim of formal verification.
