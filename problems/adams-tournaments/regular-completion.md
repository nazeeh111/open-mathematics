# Testing every marked arc of regular tournaments on thirteen vertices

Every individual arc reversal in every regular thirteen-vertex tournament removes at least **36,493** simple directed cycles. The bound is attained. Direct cycle enumeration on the extremal example gives 1,225,531 cycles before reversal and 1,189,038 afterward.

Fix u → v in a regular tournament of order thirteen and delete u,v to obtain R on eleven vertices. A vertex of R with degree four must beat both deleted vertices, one of degree six must lose to both, and one of degree five must beat just one of them. The sum of the degrees forces the same number k of vertices of degrees four and six. Write S for the 11−2k vertices of degree five. Of these, exactly (|S|−1)/2 must lie on a shortcut u → i → v. Every choice of that many shortcuts produces a valid labeled regular completion, because all other incidences are forced.

## Maximizing a single-edge change

Let Kᵢⱼ count simple paths from i to j in R, with the singleton on the diagonal. Write mᵢ=dᵢ−4, where dᵢ is the degree in R, and put

$$W=K(2\mathbf1-m)+K^{\mathsf T}m.$$

Twice the total cycle change is the sum of W over the shortcut set minus its sum over the rest of S. This follows from the [fixed-score comparison](score-fibers.md): m is the sum of the two pivot-to-R outgoing indicator vectors. The worst change over all regular completions is attained by choosing the (|S|−1)/2 largest weights in S, with arbitrary tie breaking.

The [checker](regular-completion.cpp) computes W by two recurrences on exact vertex sets. A singleton starting at j has initial weight mⱼ. To count paths ending at i on a larger subset, sum over predecessors beating i on the subset with i removed. A second channel runs on the converse with initial weights 2−mⱼ. Summing over all subsets ending at each i supplies the two terms in W. With one endpoint prescribed, there are at most 9,864,101 ordered subsets of the ten other vertices, including the empty subset. Thus each Wᵢ is at most four times that number, and even the sum over eleven vertices fits a signed 32-bit integer.

## Coverage of the eleven-vertex bases

For k=0 all eleven vertices have degree five. For k=1 nine have degree five. Delete the exceptional pair, or any pair in the regular case, and label it x → y. The nine-base generator and allowed neighbor masks are the same as in the [eleven-degree census](eleven-degree.md).

For k≥2 mark an ordered pair x → y of degree-four vertices. In the nine-vertex base obtained by deleting them each degree is in [2,6]. For k=2 alone a lower bound of three suffices because all remaining vertices have final degree five or six. The generator appends vertices successively, discarding any intermediate degree already above the upper bound or unable to reach the lower bound. Deduplication uses the [canonical adjacency word](tournament_canonical.hpp). Every deletion order of an eligible base meets those bounds.

The out-neighbor masks X,Y of x,y in the nine-base have sizes three and four, respectively. A vertex of base degree two belongs to neither, and a degree-six vertex belongs to both. Degree three forbids membership in both, degree five requires membership in at least one, and degree four imposes no restriction. These conditions are exactly the requirement that each old vertex attain degree in [4,6] in R. The two low marked vertices already have degree four by construction.

To reduce duplicate tests, rank each low vertex by the ordered pair of its numbers of out-neighbors of degrees four and six in R. Among directed pairs of low vertices minimize the lexicographically ordered pair of their ranks. Keep every tie. This invariant admits at least one mark in every base. Each printed encoding therefore represents an actual R, and every eligible R is represented. Repetitions do not affect extrema.

## Independent checks

The [labeled mass audit](regular-completion-mass.cpp) counts how many labelings the marked enumeration represents in each bin. For a nine-base H with automorphism group of size a and an extension having m admissible minimum marks, its contribution is 110·9!/(am). The factor 110 assigns the two marked labels in direction order. The 9!/a factor counts the base labelings; all masks are tried at each such labeling. The divisor m removes the freedom to choose a tied mark. The program determines a by constructing degree- and arc-preserving bijections and accumulates exact rational masses with common denominator 2,520.

Separately, remove the first labeled vertex in a prescribed score list, enumerate each of its possible out-neighbor subsets of the required size, and recurse on the remaining decremented scores. Sorting each smaller list memoizes counts up to relabeling. Multiplying the result by 11!/[k!²(11−2k)!] counts all assignments of the degrees to the eleven labels. The two labeled counts agree in the [mass transcript](regular-completion-mass.txt).

The [direct cycle check](regular-completion-check.py) rebuilds the extremal completion in each output row, verifies its degrees, and counts cycles before and after the marked reversal. It roots each cycle at its least vertex. A subset endpoint recurrence counts paths on larger vertices rooted there, and a closing arc contributes one cycle.

```sh
c++ -O3 -std=c++17 regular-completion.cpp -o regular-completion
./regular-completion 4 > regular-completion-replay.txt
diff -u regular-completion.txt regular-completion-replay.txt
c++ -O3 -std=c++17 regular-completion-mass.cpp -o regular-completion-mass
./regular-completion-mass > regular-completion-mass-replay.txt
diff -u regular-completion-mass.txt regular-completion-mass-replay.txt
python3 regular-completion-check.py
```

The first integer selects the number of independent workers. Two further optional integers select the first and last bins k, inclusive. The [result rows](regular-completion.txt) report the largest exact signed change, its shortcut mask, and the outgoing masks of a base attaining it. The two appended labels are 11 and 12 with 11 → 12.
