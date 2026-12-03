# Two median cuts at odd rank

This is a bounded numerical relaxation for normalized full-cut lattice ranks5 and7. It reuses the frozen directional-signature implementation in `rank-five.py`; it does not modify that implementation or any other research source. The run has one900-second deadline, including subprocesses and joins. An incomplete comparison produces no certified ceiling.

On a maximal chain at odd rank2q+1, the two median cuts split ranks q/(q+1) in opposite orientations. Every minimal advance at one root changes the same number r of marks: distinct minimal advances have disjoint changed men and each changes at least four men, so if there are two, both change two marks. For a directional signature, r=2 if any pair multiplicity is positive, otherwise r=3 if an exact triple K occurs, otherwise r=4. The selected central advance has the same r in reverse at the other median.

Write a,b for the first oriented median's outward costs. Advancing through the central cover shifts these to b−δ,a+δ in the reverse orientation. The safe shift sets are {4,8} for r=2, {6,8,…,24} for r=3 and {8,10,…,48} for r=4. The first was independently checked by enumerating55 four-man no-return histories with the two initial marked pairs forbidden; the only head differences were4 and8. The other sets follow from minimum event size and the no-return budgets on2r men. They deliberately retain possibly unrealizable shifts.

For each category compute U_r(a,b) by the existing cut convolution, allowing all signatures of the smaller side and only that category on the larger side. Maximize min(U_r(a,b),U_r(b−δ,a+δ)) over all feasible a,b,δ, including both cost orientations. Each actual profile satisfies both bounds. No compatibility between independently maximizing signatures is assumed; dropping that compatibility relaxes the maximum.

The source uses rank-three-exact.txt for the verified two-cut and exact rank-three budget rows; the latter is combined with252 for lower-rank classes. It uses the established outward missing-factor-one ceiling252 and unconditional budget cap in all eight-man rows. Whole/full-live and per-key first-event/triple-cost conditioning are the same as the frozen rank-five calculation. The exact six-cost frontiers are used. Inputs retain the finite-degree theorem and small-market bounds as assumptions.

```sh
python3 odd-middle.py --seconds 900 > odd-middle.txt
```

The q3 signatures split into81 pair,12 triple and1 full category; q4 has150,16,1. Results and any incomplete status are in the output. This is an independent bounded attempt, without a novelty claim or a larger workflow change.

## Archived completed result

The complete run finished in263.67 seconds. All input hashes remained unchanged.

| Exact rank | First advance r | Category ceiling | Worst(a,b,δ) |
|---|---:|---:|---|
|5|2|284|16,32,8|
|5|3|273|20,28,6|
|5|4|290|8,40,32|
|7|2|307|22,26,4|
|7|3|290|12,36,12|
|7|4|290|12,36,12|

Thus the resulting ceilings are290 at exact rank5 and307 at exact rank7. Rank5's previous290 ceiling is unchanged; rank7's previous309 is reduced by two. This does not independently improve the unrestricted311 ceiling.

The additional minimal-shift observations are valid: r2/δ8 forces the changed pair coefficient to4 in both directional views; r3/δ6 gives a positive triangle; r4/δ8 gives a positive connected four-cycle. They were not activated in a further numerical pass because neither overall worst entry uses those cases. The r2/δ4 positivity condition is already implied by the pair-multiplicity rule. No category-only rerun was performed. The remaining rank5 bottleneck is the large r4/δ32 adjacent-cover interval; additional restrictions on a no-intermediate-cut interval of that cost are a specific resource not used here.

The code, proof and output are frozen after this completed bounded attempt.
