# Keeping missing perfect matchings through a four-swap cut

This refinement uses the [width-four budget calculation](sparse-upper.md) and the [width-three ceiling of 268](sparse-width3.md). For an eight-person normalized history let f be a number of pairwise edge-disjoint perfect matchings that are entirely absent from its visited pairs. Track a bound B_f(c) on its number of ideals for cost at most c. At the root f=0. The maximum cost is 8(7−f), since at least f partners per man cannot be visited.

At four incomparable swaps the two agents of each marked unit have both met both corresponding women across the middle. Each outward history therefore omits a further whole perfect matching, the partners just across the middle cut. It is disjoint from the f already missing matchings, whose edges do not occur anywhere in the parent history. Thus any eight-person subhistory of either side can be bounded by B_(f+1). Reversing the lower history preserves its visited edge set. A continuation restricted to m live men and their current m women still omits at least (f+1) max(0,2m−8) distinct pairs: each missing perfect matching contributes at least max(0,2m−8) such edges. Accordingly its allowable cost is at most m(m−1)−(f+1) max(0,2m−8), or the running cost budget if smaller.

## Capacity shared between both sides

Each unordered pair D of units supplies eight possible cross-unit edges. The exact two-unit prefix counts λ^-_D and λ^+_D are calculated on four men with their original same-unit women forbidden. Both sides use this same set of eight available edges. To compare their labels, interchange the two initial women in each unit on one side. The sets of newly visited edges from the two histories are disjoint by no return in the original chain. The [four-person replay](paired-resources.py) enumerates all such local histories, including immediate stops, and records the minimum combined cost k(x,y) realizing counts x,y. It discards impossible pairs. Discarding all but the least cost for a pair relaxes the constraint. Independent choices of local labels on different unit pairs also give a relaxation.

The f preexisting missing factors occupy no same-unit edges at this cut. Across the six bins let b_D count their edges in bin D. Each unit has 2f outgoing and 2f incoming edges in these factors, hence incident bin sum 4f. Adding the degrees of two units and subtracting those of the opposite two shows that opposite bins have equal b. The three common values, one per opposite-bin pair, sum to 4f. For D and its complement the common value cannot exceed 8−max(k_D,k_complement), where k_D=k(λ^-_D,λ^+_D). The sum of these three upper bounds must reach 4f. This is a necessary test, and the bounds do not assume every surviving pair of tables is realizable.

On a triple of units the f missing factors occupy exactly 4f edges, since it contains one bin from each opposite-bin pair. The entire outward history supported there also omits the six across-the-cut mate edges. Its cost on six people is at most 24−4f. If the condition makes an entire cut impossible, keeping a bound for it is harmless. The code also uses the six-person boundary calculation with floor zero. At a fixed triple, its three two-unit prefix counts are known. Keep every six-person boundary table whose three pair entries are at least those counts plus one, and take the greatest surviving full coordinate. A true six-person history has some dominating table in this exhaustive list. Intersecting that upper bound with the degree cap and the previous ceiling of 38 therefore preserves every real continuation.

## Calculation

For f from seven down to zero, the code combines width-three and four-swap bounds for all budgets using the already checked B_(f+1) when needed. For B_7 only cost zero is possible. The initial degree and small-market estimates, the prefix enumeration and the residual budget calculation are the ones in the original sparse proof. For unchanged width-three ceilings through 268, replay both the original and strengthened width-three checks. [Inherited-factor recurrence](missing-factor.py) · [Baseline no-repeat join](resource-cut.py) · [Per-budget output](missing-factor.txt)

```sh
c++ -O3 -std=c++17 cut-block.cpp -o cut-block.local
./cut-block.local 6 3 proper 0 | diff - six-exact.txt
c++ -O3 -std=c++17 sparse-budget.cpp -o missing-budget.local
python3 missing-factor.py | diff - missing-factor.txt
```
