# Structured counterexample search

The question asks whether every state of every complete, strongly connected,
synchronizing DFA on $n\ge 2$ states has a word of length at most $2n-2$
that avoids it. The searches here cover specified neighborhoods and transition
classes. They found no counterexample in those ranges.

## Reproduce

Run from this directory with a C++20 compiler and Python 3.10 or later.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic mutate.cpp -o /tmp/state-avoidance-mutate
/tmp/state-avoidance-mutate 5 16 40000 > /tmp/state-avoidance-results.txt
/tmp/state-avoidance-mutate 7 10 exception > /tmp/state-avoidance-exception.txt
/tmp/state-avoidance-mutate 8 16 chain > /tmp/state-avoidance-chain.txt
python3 chain_alphabets.py 8 8 --target 0 > /tmp/state-avoidance-chain-alphabets.txt
diff -u results.txt /tmp/state-avoidance-results.txt
diff -u exception.txt /tmp/state-avoidance-exception.txt
diff -u chain.txt /tmp/state-avoidance-chain.txt
diff -u chain-alphabets.txt /tmp/state-avoidance-chain-alphabets.txt
python3 verify.py results.txt
python3 verify.py exception.txt
```

The C++ search uses breadth-first traversal of images of the full state set.
A state is first avoided when the traversal first produces an image omitting
it. Any image is explored at its earliest depth, so duplicate images are
discarded. Candidates that can improve a recorded maximum, including the
maximum for alphabets in which every letter is essential, are checked for
strong connectivity and synchronization. Synchronization is equivalent to
the existence of a merging word for every unordered pair. Computing which
pairs reach the diagonal gives the synchronization check.

The Python verifier takes the transition rows in every retained witness and
independently searches preimages of each singleton target. An empty preimage
is equivalent to avoidance. It checks strong connectivity from every
individual state and computes a reset word by forward search. It also checks
the displayed avoiding words by applying them to the full state set, and
checks whether removing each letter breaks strong connectivity or
synchronization. The columns it prints are state count, search phase,
alphabet size, number of essential letters, target, its exact distance, one
shortest avoiding word, and one shortest reset word. States are zero-based.
In a transition row, characters `a`, `b`, and so on encode destination
states 0, 1, and so on. In a word, the same characters encode letter
indices.

## Mutation neighborhoods

The seed `reference` is the binary family $A_n$ from Section 2 of
Ferens, Szykuła, and Vorel. It has threshold $2n-3$ for the tested
$n\ge 6$ and 8 at $n=5$. The independent seven-state example in
their Figure 3 has threshold 12 and seeds the `exception` run.
[Lower Bounds on Avoiding Thresholds](https://doi.org/10.4230/LIPIcs.MFCS.2021.46)

- `binary-two-edits` tries all tables differing from the binary seed in
  at most two transition destinations. `ternary-two-edits` repeats
  this around five length-three templates, starting with a duplicate
  of either original letter, the identity, or either composition of
  the two original letters.
- `split-state` adds a state by copying the outgoing transitions of
  an existing state and redirecting each nonempty subset of incoming
  transitions to the copy. It also varies any one outgoing transition
  of the added state. `split-state-two-edits` takes the best resulting
  three-letter automaton with all letters essential and exhausts its
  two-edit neighborhood. The inherited outgoing transitions alone
  give a quotient onto the previous automaton, so these copies serve
  as controls. The outgoing-arrow variations can break that quotient.
- `mutation-walk` uses seeded pseudorandom edits around these templates,
  including some four- and five-letter automata. The acceptance rule
  prefers higher avoidance distances and allows occasional lower scores.
- `exception` starts from Figure 3, tries state splitting around prior
  records, inserts blocks of new states into each edge of its
  nontrivial cycle of the second letter, and searches the resulting
  two-edit neighborhoods. At eight states it tries every choice of
  the new state's outgoing arrows in each binary or ternary split
  and searches 707,925 eight-state ternary tables within three edits
  of the best example with all letters essential. Its maximum is 13.

The `count` rows give the number of generated tables, the number whose
letters are pairwise distinct, the number rejected at the stage that checks
strong connectivity and synchronization, and the number exceeding the
bound. Generation can revisit the same table. The number with pairwise
distinct letters consequently counts trials and can include repeats of
an automaton. The rejection column counts only candidates that reached the
hypothesis checks. A `witness` row reports the maximum among valid
candidates for that phase, with an `-essential` suffix and one row per
alphabet size when all its letters are essential.

## Common-chain ternary class

For each $n=8,\ldots,16$, the `chain` mode exhausts the following
restricted ternary case for target 0. Every letter sends
$i\mapsto i+1$ for $3\le i<n-1$, and sends each of $0,1,2,n-1$
to one of $0,1,2,3$. The search discards transformations in which
the target is off-cycle, since at most $n$ repetitions already avoid
it. It then discards pairs with a short avoiding word, since adding
letters cannot make that word unavailable. For a counterexample using three
distinct transformations, every pair must pass this filter. The checker
also tests each surviving pair directly, which covers automata that use
two distinct transformations. One transformation cannot give both strong
connectivity and synchronization on multiple states. Repeated letters
have no effect on which images are reachable at a given depth.

Each row of `chain.txt` gives $n$, the retained transformations, retained
pairs, triples surviving pair screening, triples that also meet the
strong-connectivity and synchronization hypotheses, and counterexamples.
For each $n$, the checker reached 1,661 eligible triples after the
cycle and pair filters, and each had an avoiding word within the bound.

## Eight-state common-chain class with arbitrary alphabets

The Python script exhausts all alphabet sizes in that same transition
class for $n=8$ and target 0. Every counterexample alphabet must be a
clique of the pair-compatibility graph, and every clique is contained
in a maximal one. Strong connectivity also requires at least one letter
that moves the target. The script starts from these maximal cliques and
branches over the choice of the first selected letter that moves it.

At each branch an allowed alphabet contains every remaining possibility, and
a required subset contains the letters that must be selected. Any subalphabet
of a disconnected or nonsynchronizing allowed alphabet inherits that failure.
If a short avoiding word uses only required letters, the entire branch
has an avoiding word. If a short avoiding word uses a set of allowed letters,
every prospective counterexample must omit at least one of those letters.
Branching on the first omitted letter covers these possibilities. The
preimage BFS computes an avoiding word's support by accumulating letter
indices along the traversal.

The saved output gives $n$, target, retained transformations, compatible
pairs, maximal cliques, visited branch nodes, visits satisfying the two
automaton hypotheses, and counterexamples, respectively. The search
covered 93 maximal cliques and found zero counterexamples. Branch counts
are visits, since different required subsets can share the same allowed
alphabet.

## An exact ternary construction from the search

Let $B$ be a complete, strongly connected, synchronizing binary DFA
and let $p$ have maximum avoidance distance $d$ in $B$.
Add one state $s$, extend both letters to fix $s$, and add a third
letter $c$ that transposes $p,s$ and fixes every other state.

Until the first omission of either $p$ or $s$ from an image of the
full state set, each occurrence of $c$ fixes the image as a set.
The first omission therefore occurs under an original letter and
omits $p$, because both original letters fix $s$. Delete earlier
occurrences of $c$ to obtain an original-alphabet word avoiding $p$,
so the first omission takes at least $d$ letters. Omitting $s$
requires at least one further letter. Conversely, if $w$ is an
original word of length $d$ avoiding $p$, then $wc$ avoids $s$.
Every original state can still be avoided with at most $d$ letters
by using an original word, so the enlarged automaton has exact
threshold $d+1$.

The enlarged DFA is strongly connected via the transposition. Take
an original reset word $u$ ending at a state $r\ne p$, which exists
by strong connectivity of $B$. Then $ucu$ resets the enlarged DFA
because $u$ first sends its full state set to `{r,s}`, and $c$
sends that set to `{r,p}` in $B$.

For $B=A_{n-1}$ with $p=q_1$, all three letters are essential for
strong connectivity. Removing $c$ isolates $s$. Removing the
second original letter makes the first letter's cycle on
$q_4,\ldots,q_{n-1}$ closed. Removing the first original letter makes
`{p,s}` closed. Thus $n\ge 8$ gives a family with exact threshold
$2n-4$. Applying the construction to the Figure 3 example instead
gives an eight-state essential ternary automaton of threshold 13.
Deleting the first original letter again closes `{p,s}`, and deleting
the second closes `{p,s,q6}` in the numbering of Figure 3.
