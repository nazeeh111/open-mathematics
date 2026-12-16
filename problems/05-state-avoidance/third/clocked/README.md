# A gate on disjoint permutation cycles

Take a binary automaton with a distinguished state q and k disjoint
registers of positive lengths ℓ₁,…,ℓₖ. The letter b fixes q and rotates
each register by one position. The letter a maps q to the first
register's anchor and maps each phase of every register to q or to one
of the k anchors. This branch targets q. It tests whether the cheap
actions can preserve q until several cycles align at a more expensive
joint phase.

## Exact weighted reduction

A shortest q-avoiding word starts with a, since b is a permutation and
the starting image is the full state set. Its last letter is also a,
since b fixes q and preserves membership of q in any image. Immediately
after each a, the image consists of anchor states and possibly q.
Consequently, after the initial a, the problem is a shortest path on
the nonempty subsets of k+1 symbols. From a subset S, use the edge
labeled t to apply bᵗa at cost t+1. For anchor i the edge's output is
the row entry in phase t mod ℓᵢ. Symbol q always maps to anchor 1.

The initial vertex is the set of outputs of a on the full state set
and has initial cost one. The goal is any vertex missing q. Testing
synchronization amounts to reaching any singleton, since b preserves
cardinality. Take t in the range from zero through lcm(ℓ₁,…,ℓₖ)−1:
larger t has the same action as its least nonnegative residue and
costs more. To rule out length at most 2n−2, one may additionally cap
the total cost at 2n−2. The graph on q and the register indices, with
edges given by the possible a outputs from each register, tests strong
connectivity of the original DFA. Every phase of a register is
reachable from any of its phases by b.

A full-anchor image cannot stay uncompressed through a long interval
solely by imposing incompatible periods. For each output y, the
number of anchor states sent to y by bᵗa is a constant contribution
from q plus a sum of periodic indicator functions. Its difference
from one satisfies the monic recurrence with shift polynomial
∏ᵢ(T^ℓᵢ−1), of order n−1. If bᵗa permutes the k+1 anchors for the
first n−1 consecutive t values, every such difference vanishes
throughout that interval and hence for all t≥0. In the strongly
connected case the image of the initial a contains every anchor,
so this permutation behavior would rule out synchronization.
Any synchronized instance therefore has an early rank decrease after
the initial a. Later phases may still delay target avoidance after
that compression.

## Results

The exact three-register run enumerates all row tables through n=10,
taking ℓ₂≤ℓ₃ because those labels can be exchanged. For each of the 50
period tuples it tries every 4-ary assignment to the n−1 phase rows.
The run covers 5,157,440 assignments, of which 2,092,696 are strongly
connected and 2,072,990 are also synchronizing. None exceeds 2n−2.
With periods 1/1/1, no table qualifies. The largest distance is 11 at
n=10, with periods 2/2/5 and rows `20 03 02020`. A shortest word is
a²bab⁶a.

Two seeded mutation runs make 300,000 trials for each of 22 period
tuples for three through five registers, including coprime periods and
tuples whose first register is longest. Mutations change an output,
swap two phases, shift one register's row, or change all occurrences
of one output within a row. The longest distance found is 44 at n=54
with periods 29/11/13. A shortest word is ab¹²ab³ab²⁵a. A candidate
must be strongly connected and synchronizing to be recorded. None
exceeds 2n−2. Individual trials can revisit the same table.

The separate replay (by the author) reconstructs the full two-letter automaton
and explicitly explores its images by breadth-first search, one
letter at a time. It verifies strong connectivity, synchronization,
and exact ordinary avoidance lengths for all 430 retained records.

## Reproduction

The records show n, the exact distance, and the phase rows as digit
strings. A zero denotes q and digit i denotes anchor i. The exhaustive
count columns show the three periods followed by total tables,
strongly connected tables, strongly connected synchronizing tables,
and candidates exceeding the proposed bound.

```bash
c++ -std=c++17 -O3 -Wall -Wextra -pedantic search.cpp -o /tmp/entry05-clocked
run() {
  local seed="$1"
  shift
  local tuple
  local -a periods
  for tuple in "$@"; do
    read -r -a periods <<< "$tuple"
    /tmp/entry05-clocked 300000 "$seed" "${periods[@]}"
  done
}
run 13821 '3 4 5' '4 5 7' '5 7 11' '7 8 9' '7 11 13' '9 11 13' \
  '11 13 17' '2 3 5 7' '3 4 5 7' '5 7 9 11' | diff -u results.txt -
run 13822 '11 2 3' '11 3 4' '17 3 5' '17 7 11' '23 3 7' '29 3 5' \
  '29 7 11' '29 11 13' '13 12 11 5' '17 11 7 3' '17 7 5 3 2' \
  '19 11 7 5 3' | diff -u long-anchor-results.txt -
python3 - <<'PY'
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

with TemporaryDirectory() as directory:
    witness = Path(directory) / 'witness'
    counts = Path(directory) / 'counts'
    with witness.open('w') as out, counts.open('w') as err:
        for n in range(4, 11):
            for first in range(1, n - 2):
                for second in range(1, n - first - 1):
                    third = n - 1 - first - second
                    if second <= third:
                        run(['/tmp/entry05-clocked', '0', '0',
                             *map(str, (first, second, third))],
                            stdout=out, stderr=err, check=True)
    run(['diff', '-u', 'exhaustive-results.txt', witness], check=True)
    run(['diff', '-u', 'exhaustive-counts.txt', counts], check=True)
PY
python3 -B verify.py | diff -u verified.txt -
```
