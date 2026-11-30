# Iterated partial-fiber splitting

Use the [exact transfer](README.md) with h(p)=p and a nonempty
P contained in h⁻¹(p)∖{p}. After adding q₁, call the new letter c₁
and write F=c₁⁻¹(p). Then

```text
F = {q₁} ∪ (h⁻¹(p) ∖ P).
```

In particular, F contains both p and q₁. A second application of
the transfer using c₁ and target F adds q₂ with exact distance
d_{E₁}(F)+1. If E₁ is strongly connected and synchronizing,
this second extension inherits both properties. One can retain or
omit the original lifted h in E₁. Its omission preserves the first
target distance. Global hypotheses for the smaller alphabet can
be checked separately.

## Delay from the emitted token

At the first omission of q₁, the final c₁ sends the previously
present q₁ token to p. Any continuation avoiding F must take
that token outside F. With δ the shortest single-state distance from
p to outside F, this gives

```text
d_{E₁}(F) ≥ d_B(P)+1+δ.
```

For this construction the part of the lower bound made from the
first omission and one token's travel has a linear limit. Let D
be the first t such that Xhᵗ is disjoint from P. All P states
are transient because h takes them to its fixed point p.
A longest path ending in P under h has D distinct vertices. Its
last vertex is in P, and each earlier vertex is outside h⁻¹(p),
so all D vertices lie outside F in E₁. Thus D≤m+1−|F|, where m
is the number of original states. Also δ≤|F|−1. A shortest path
out of F visits no vertex twice and cannot visit q₁ before leaving
F, because c₁ only enters q₁ from P, and P is disjoint from F.
Since d_B(P)≤D, it follows that d_B(P)+δ≤m. A higher distance in
the second extension would have to come from controlling several
tokens after the first omission.

Repeating the transfer with the full F leaves only q₂ in the next
p-fiber. Splitting a proper subset of F that contains q₁ can preserve
additional members for another stage. The construction preserves the
number of cycles in its distinguished letter. For the first split,
only transient arrows are rerouted and p stays fixed. At any later
split, a cycle through p either stays the same or gains one vertex
along its unique incoming cycle edge to p. In particular a one-cluster
base h stays within the [one-cluster bound](../../resume/cycles/).

## Computation

Two deterministic mutation runs explore initial bases of size 5
through 14, each with two variable rows and 400,000 trials per size.
The fitness objective is the exact avoidance distance of F in E₁.
The runs differ in whether E₁ retains the lifted h. They require
strong connectivity and synchronization of E₁ before retaining a
new distance record, and every retained E₂ is independently checked
using forward image search. With h retained, the largest exact E₂
distance is 17 on 16 states. With h removed, it is 20 on 16 states.
The closest gap to 2n−2 among the two runs is three letters below
the bound.

A separate finite exploration starts from the retained E₁ records
whose residual fiber sizes are between three and five. At each stage
it checks every subset of that fiber containing the newest target,
including both endpoints. It continues through nontrivial proper
subsets with at least two members, retaining the previously
distinguished letter. It verifies 612, 1,820 and 2,256 choices at the
second, third and fourth stages. The greatest distances at these
stages are 13, 12 and 12, all below the corresponding bounds.

The [tight binary example](README.md) also seeds a separate one-step
state-split search. For each choice of state to copy, it tries every
nonempty subset of its incoming arrows to redirect to the new state,
all possible outgoing arrows from the new state, and both copies as
targets when the old target is copied. It uses only the inherited
target otherwise. The 2,816 trials give a maximum of 13 on eight
states after filtering for strong connectivity and synchronization.
Every retained split witness is replayed independently.

## Reproduction

The series records show the original distance, residual-fiber
bit mask, base size, number of base letters, first extension's
avoidance distance for the residual fiber, initial target bit mask,
p, and base transition rows. The split records use base-search
format and end with the number of trials and new excess records.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -pedantic search.cpp -o /tmp/entry05-amalgamation
/tmp/entry05-amalgamation split-binary | diff -u binary-split-results.txt -
for mode in keep drop; do
  for m in 5 6 7 8 9 10 11 12 13 14; do
    /tmp/entry05-amalgamation series "$m" 400000 2 "$mode"
  done | diff -u "series-$mode-results.txt" -
done
python3 -B verify_series.py | diff -u series-verified.txt -
```
