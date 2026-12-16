# Three anchors feeding one outer cycle

The clock letter a fixes q. Every other state lies on a common cycle
of length L or on a tail feeding it. The gate b sends q to an anchor p
and each other state to one of q,p,s,t. The three anchors p,s,t can lie
at arbitrary positions on the cycle or in the tails.

## Exact weighted search

Every gate image consists of the four listed symbols. Enumerate the
15 nonempty anchor masks. For each mask, the edge labeled u applies
aᵘb and costs u+1. Also initialize each mask reached by aᵘb from the
full state set at cost u+1. The latter allows initial clock steps to
remove tails. If D is the maximum entry depth, clock actions repeat
with period L from u=D onward. Therefore u from zero through L+D−1
suffices, and the program uses the safe bound L plus the number of
tails. A shortest word avoiding q ends in b because a preserves the
membership of q. Singleton reachability in the same graph checks
synchronization.

Tail targets are avoided by aᴰ. If L≥4, any prescribed outer cycle
state can be avoided within D+4 letters. After baᴰ there are at most
three outer tokens, all on the cycle. Each forbids at most one of
the next four rotation lengths 0,1,2,3 for the target. Thus one of
those rotations omits it.

## Exact stretch of the tight example

Place the anchors on three tails, with p→2 on the cycle and
s→t→1 under a. Let b act by

- q→p, p→q, s→s, and t→t.
- Cycle position 1→s and every other cycle position→q.

At L=3 this is the [tight seven-state binary example](../amalgamation/).
For every L≥4 the exact q distance is L+6.

Indeed, every post-gate image before the first avoidance contains q
and p. From p a gate can avoid q only after a positive multiple of L
clock steps. At such a time, both s and t would emit q if present.
Consequently a successful gate must start from the anchor mask
{q,p}, then wait a positive multiple of L. The first {q,p} occurs
as the image under ba³b, at length five. For the lower bound on its
first occurrence, a prefix aᵘb of length at most four reaches the
full mask or {q,p,s}. After two gates through depth four, a block
with zero or one clock step on the full mask preserves the full
mask. A block with two clock steps gives {q,p,s}. Any third or
fourth gate through depth four thus preserves the full mask, and a
second gate can only follow {q,p,s} with no intervening clock step,
which preserves {q,p,s}. Hence ba³baᴸb is optimal. Its terminal
image is {p,s}, and another a³b merges that pair to q. For strong
connectivity, q reaches p and the cycle, position 1 reaches s and
then t, and other cycle positions reach q.

## Sparse and dense cycle tapes

Let A be the set of cycle positions where b emits a state other than
q, and put Z=C∖A. If 3|Z|<L, the bound follows for q. After the first
gate, clock all anchors to the cycle. Across the next 3|Z|+1 shifts
each of the at most three outer anchors contributes at most |Z| bad
positions. A common good shift gives a word of length at most
D+3|Z|+2.

If 3|A|<L and L≥5, the bound also follows. Clock all anchors to the
cycle after the first gate and choose a common all-zero shift among
the next 3|A|+1 possibilities. The resulting image is contained in
{q,p}. From this pair, some clock prefix followed by b avoids q
within D+|Z|+1 steps if A is nonempty. If A is empty, synchronization
requires that p has a nonzero gate output at some transient phase,
since otherwise {q,p} is invariant under all gate blocks. The total
length is at most L+2|A|+2D+3≤2L+2D≤2n−2.

## Computation

The first mutation run takes 350,000 trials for each of 13 cycle
lengths with three tails. Another uses 250,000 trials for each of 24
combinations with one, two, four, or five tails. Moves alter a single
gate output, replace a contiguous cycle block, change a tail
destination, or move an anchor. A beam search also stretches the best
seeds by inserting one phase anywhere on the cycle, keeping 80
distinct candidates per length through L=45. The largest exact
distance found is 46 at n=34. The inherited tight n=7 case attains
equality, and n=9 and n=11 witnesses come within one letter of the
bound. The separate verifier (by the author) reconstructs all full DFAs and
checks exact avoidance and synchronization by forward image search.

The exhaustive subfamily has a two-link tail and a separate
one-link tail, with all three tail states serving as the gate
anchors. Rotation fixes the separate tail's cycle attachment to
position 1. The enumeration tries every attachment of the two-link
tail, all three choices of the anchor p hit by q, and every gate
tape on the other states. The unused names s,t can be assigned in
fixed order. For L=3 through 7 it covers 27,955,200 tables,
including 23,234,752 strongly connected synchronizing tables,
with no violations. The count columns give the cycle length,
tables, strongly connected tables, strongly connected synchronizing
tables, and violations.

A saved witness row gives L, the number of tails, the exact q
distance, anchors p,s,t, the destination of each tail, and the gate
tape. Use states 0=q, 1 through L for the outer cycle, and L+1
onward for the tails. Digits 0,1,2,3 in the tape encode q,p,s,t.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -pedantic search.cpp -o /tmp/entry05-shared-tails
for length in 3 4 5 6 7 8 9 10 12 15 20 25 30; do
  /tmp/entry05-shared-tails "$length" 3 350000 13200
done | diff -u results.txt -
for tails in 1 2 4 5; do
  for length in 4 6 8 12 18 24; do
    /tmp/entry05-shared-tails "$length" "$tails" 250000 13201
  done
done | diff -u tail-counts-results.txt -
/tmp/entry05-shared-tails stretch 45 80 < results.txt | diff -u stretch-results.txt -
for length in 3 4 5 6 7; do
  /tmp/entry05-shared-tails exhaust "$length"
done 2>/tmp/entry05-shared-tails-counts.txt | diff -u exhaustive-results.txt -
diff -u exhaustive-counts.txt /tmp/entry05-shared-tails-counts.txt
python3 -B verify.py | diff -u verified.txt -
```
