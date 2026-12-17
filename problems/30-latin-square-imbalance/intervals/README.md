# Prescribing row distances in Latin squares

**Open in general.** At order $n=3k+1$ equality requires every unordered pair in a single Latin square to have distance $a=3k(k+1)$ or $a+2$, with exactly $k$ upper partners per row. This includes the empty condition at order one. [The earlier certificates](../#what-equality-requires) reach every eligible order through 85 and also 97. The first gap is 88. Both preprints below give partial results.

## One square with few exceptional pairs

[Prescribing distances on almost all row pairs of a Latin square](near/near.pdf) · [LaTeX](near/near.tex) · [Source bundle](near/near-arxiv.zip)

For every sufficiently large order $n$ and **any even** $d$ within $n$ of $n(n+1)/3$, Theorem 1.1 constructs one Latin square with $D=d$ on all but $O(n(\log n)^C)$ unordered pairs. At eligible orders $n>1$, a constant target forces at least $n/2$ exceptions, since the mean at each row is nonintegral. The [last section](near/freedom.tex) gives independent prescriptions between bundles of rows under a bound on row sums of deviations. In particular, a single square can agree with the two required values on a specified regular graph pattern outside the same number of exceptions.

Pairs within bundles have very small distances. Their total error can be large. These theorems control the **number** of exceptions and give no general improvement to the minimum imbalance.

## Cyclic squares, averages and restrictions

[Prescribed row distances and column intervals in Latin squares](intervals.pdf) · [LaTeX](intervals.tex) · [Source bundle](intervals-arxiv.zip)

- [Section 10](periods.tex) gives a single cyclic square at every sufficiently large eligible order with either chosen endpoint on all but $O(n^{8/9}(\log n)^{4/3})$ of the nonzero shifts. Targets may vary by reflected pairs of residue classes. One excluded shift has distance $o(n^2)$. For $q=9^d$ with large $d$ and $n=(q+2)(q^2-1)$ a separate construction realizes the upper endpoint on all but $O(n^{2/3}\log n)$ nonzero shifts. Its antipodal distance is too large for attainment.
- [Section 7](flat.tex) allows independent endpoint choices on four intervals totaling $n/3-O(1)$ shifts up to sign. These shifts cover two thirds of the pairs up to $O(n)$. [Section 3](prescription.tex) treats arbitrary sets of at most $c\sqrt n$ shifts with the required parity, including the stronger congruence at the antipode.
- [Section 5](linear.tex) realizes the exact target of **any** $k$-regular graph as an average of $q$ Latin squares for $q\ge Cn$, $n\ge88$. [Section 8](cycliclist.tex) gives every cyclic target as an average of any $q\ge(\log n)^{45}$ cyclic squares for large eligible $n$. An average can conceal opposite errors in its summands.
- Sections 11–15 bound repeated rank partitions, prefixes and contiguous subsquares, and [exclude a family defined by leading ternary digits](ternary.tex). At order 88, an attaining square could have a proper Latin subsquare on at most 12 consecutive columns, or at most six at either end. The exponent $73/29$ in Section 12 concerns the specific arrangement and movement bounds of the earlier construction. It gives no such lower bound for the unrestricted minimum.

## Reproduction and scope

Each archive contains one complete amsart manuscript and the shared [ancillary guide](ancillary.txt), Lean project and checks. Run pdfLaTeX three times with shell escape off on the root TeX file in a fresh extraction. To regenerate both source archives from this directory use `python3 -B package.py`. The following commands run from this directory in the checkout, or from `anc/intervals` in either archive.

```sh
for test in checks/*.py
do
    python3 -B "$test" || exit 1
done
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true Verification.lean
lake env lean -DwarningAsError=true PrefixCheck.lean
```

The 19 checks use the Python standard library with assertions enabled. They include all 576 squares of order four, a noncyclic example, 24 twelve-block layouts over the twelve residue classes, and two reduced digit constructions at orders 12796 and 35881. The [trace test](checks/trace.py) verifies 2,268 directed shifts in six reflected pairs of classes at order 147598. The [single-orbit example](checks/reflected.py) checks 14 selected shifts at order 544480 and confirms failure at the antipode. The order-88 lift in [groups.py](checks/groups.py) tests selected constraints only.

[Lean 4.19.0](lean/lean-toolchain) checks the imported equality criterion and finite certificates, partition and prefix inequalities, rank allocations, the passage from slot data to Latin tables, the integral inverse for the twelve-block equations, insertion and slope identities, and the [two trace coordinates](lean/TracePairs.lean) under a field involution. The [audit](lean/Verification.lean) and [prefix audit](lean/PrefixCheck.lean) use only standard Lean foundations. The large-order existence arguments, analytic estimates, complete prescriptions, subsquare bounds and projective obstruction remain paper proofs. There is no formal proof here of unrestricted attainment.

## Prior work and credit

[Xia, Gomes, Selman and Szeider](https://arxiv.org/html/2603.08322v2#S4) prove the lower bound and give attainment through order 52. [Trlstanc and contributors](https://github.com/Trlstanc/latin-square-imbalance/tree/feb33ce1b9bba6efacb62debac062a2a5db1e19d) collected the witnesses through 79. [retiredrats](https://github.com/lefttosolve2/open-math-agents/pull/165795) supplied order 85, a quarter-turn construction, necessary conditions and earlier results on simultaneous shifts and averages. [Nazeeh Abdul-Hadi](https://github.com/nazeeh111/open-mathematics/tree/9e370f9007efd167b4b3524d967d9963dfd6dd23/problems/30-latin-square-imbalance) gave the order-82 and order-97 certificates, the latter using the quarter-turn idea. See the [earlier article and credits](../README.md) for provenance and the separate status of its general upper bounds.

The [public existence question](https://lefttosolve.com/p/aist-latin-square-imbalance-1-mod-3.R1.H2) asks for all eligible orders. A search by title and statement across public proofs, papers and the repository branches found no complete answer. These two unrefereed drafts were developed with Codex assistance in the mathematics, writing, programs and Lean proofs. Separate automated reviews of the arguments informed revisions. External peer review is outstanding.
