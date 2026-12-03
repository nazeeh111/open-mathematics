# Fusing two sites of the nine-party phase parent

Choose any two sites of Kitamura's AME(9,6). No nonzero complex linear map from their 36-dimensional joint space to a single six-dimensional output gives AME(8,6). This includes arbitrary entangling unitaries on the chosen pair followed by a single-site measurement. The same exclusion holds on all three continuous Ising curves reported in Pandya's nine-party catalogue, for every real angle and every choice of pair. [Kitamura's tensor](https://github.com/KitaKen1/ame-9-6-lean/tree/500ee827dffbeed9bb2ed502adcd6690943a7463)

## The effect equations

Write D for the two fused sites and S for any four untouched sites. T contains the three other untouched sites. For a fusion map A only the positive effect $E=A^*A$ enters the four-site reduced matrix on S. Its rank is at most six. For distinct words u,v on S that off-diagonal entry, before normalization and up to the positive parent normalization, is

$$
\sum_{k,l} E_{lk} \sum_t F(k,u,t)\overline{F(l,v,t)} .
$$

Here k,l range over 36 possible labels on D and t ranges over the 216 labels on T. Since the parent is four-uniform, the identity effect solves all homogeneous off-diagonal equations. On each of the 36 choices of D their complex span has dimension 1295. Hence every solution is scalar, so a nonzero effect cannot have rank at most six.

## Nine Fourier sectors

Use the sixth-root phase polynomial in the [one-site certificate](nine_projection.md). Drop the phase internal to D by conjugating E by the corresponding diagonal unitary, and drop the internal S phase by rescaling the row. The internal T phases cancel. Write the ket label on D as $(a,z+\delta)$ and the bra label as $(b,z)$, with a,b two-bit words and $z,\delta\in\mathbb F_3^2$. The phase change as z varies is precisely $\omega^{f\cdot z}$, independent of a,b,δ and the exterior label. Explicitly, for each $j\in D$,

$$
 f_j=\sum_{s\in S} C_{js}(u_{s,\rm trit}-v_{s,\rm trit})
                     + B_{sj}(u_{s,\rm bit}-v_{s,\rm bit}) \pmod 3 .
$$

Therefore each equation sees just one Fourier component in z and is a row on $4\cdot4\cdot9=144$ entries indexed by a,b,δ. The transform on the effect entries is invertible. To obtain that row, take z=0 and multiply the retained-to-D phase by the three one-site sums for T. Reduction modulo seven with $\exp(\pi i/3)\mapsto3$ retains invertibility of the Fourier transform. Modular elimination finds 143 independent rows for f=0 and 144 for each other f. Summing gives the certified complex lower bound 1295. The parent identity gives the matching upper bound. Only nonzero minors are used in lifting the ranks.

## Product filters on retained sites

Additional local filters can be absorbed as follows. Output single-site flatness forces every successful fusion map to have full row rank, since the other filters cannot increase it. Write it as an invertible output filter times a coisometry. Immediately after the coisometry all eight single-site marginals are flat: this follows from two-site flatness on D and three-site flatness on D together with any untouched site. Any subsequent filters into an AME must be invertible and, between two locally maximally mixed pure states, act on the input vector as local unitaries times a scalar by the [convexity argument](nine_projection.md#additional-local-filters). Thus they cannot evade the effect obstruction. A quantum operation with several Kraus operators producing a pure target would have to produce that same ray in each nonzero branch of the mixture. The single-map exclusion applies to every such branch.

## Replay

From the problem directory, run

```sh
python3 nine_fusion.py > /tmp/ame25-fusion-input
c++ -O3 -std=c++17 nine_fusion.cpp -o /tmp/ame25-fusion
/tmp/ame25-fusion 300000 --samples < /tmp/ame25-fusion-input > /tmp/ame25-fusion-samples
python3 nine_fusion_direct.py < /tmp/ame25-fusion-samples
```

The C++ verifier checks all 36 pairs with a fixed pseudorandom seed per pair and stops only when the target is attained or the search budget is exhausted. Failure to attain the rank returns a nonzero exit code. The optional sample output includes one nonzero row from each pair and Fourier sector. The independent NumPy test constructs the full phase amplitudes and sums the 216 exterior labels directly. It compares all 1296 entries of each of these 324 rows up to the omitted common phase. Neither verification uses floating-point arithmetic.

## The three continuous-family bases

All 36 fusion pairs have rank 1295 at each of the three [Pandya family bases](nine_catalogue.md#continuous-phase-curves). To cover every angle along $\exp(itZ_iZ_j)$, keep only equations whose dependence on t can be removed by rescaling a row or conjugating the effect by a common unitary. If both edge ends are fused, the entire gate is absorbed into A. If neither is fused, keep equations with both ends in S or neither, or for a crossing edge require identical binary digits at its retained endpoint in the two internal words. If just one end is fused, fix its partner's binary digit to zero in both retained words. This changes the effect by a fixed unitary conjugation on the fused pair, preserving the scalar kernel. Some restricted tests certify the full 1295-dimensional span. A partial translation twirl proves additional all-angle exclusions even when the restricted rank is smaller. In the common conjugated effect coordinates, the Fourier blocks are exactly the character components for conjugation by the nine simultaneous trit translations on the fused pair. Rank 143 in sector zero fixes the invariant component to a scalar. Rank 144 in any nonzero sector f forces that component to vanish, and Hermiticity forces the component at −f to vanish as well. Average the effect under the three translations perpendicular to f. The average keeps precisely the components at 0,f,−f, and thus equals a positive scalar identity of rank 36 for any nonzero positive effect passing the test. But averaging three translates of a rank-at-most-six effect gives rank at most 18. This contradiction supplies the additional exclusions. All earlier conjugations of E are fixed unitaries across the chosen equations and preserve rank, positivity and Hermiticity.

At the special angles $t=\pi/4$ modulo $\pi/2$, the gate agrees up to local phases with a binary controlled sign. Toggling the edge in G therefore gives a standard phase tensor. All 108 base-pair tests at these three Clifford corners reach rank 1295.

To reproduce, use the pinned JSONL input in [the catalogue instructions](nine_catalogue.md#replay). For F1 use the commands below. For F2 replace the ID and edge with N9_s1101_i011 and 0 7; for F3 use N9_s1106_i022 and 1 2.

```sh
python3 nine_fusion.py --catalogue /tmp/ame25-nine.jsonl N9_s0507_i009 > /tmp/ame25-fusion-input
/tmp/ame25-fusion 300000 < /tmp/ame25-fusion-input
/tmp/ame25-fusion 150000 --edge 4 8 < /tmp/ame25-fusion-input
```

To check a Clifford corner append `--toggle 4 8` to the Python command for F1, and run the executable without `--edge`. Use the corresponding edge for F2 and F3.

The restricted search reports certified lower bounds for each Fourier sector. It then tests whether the remaining linear kernel can contain a positive effect of rank six. The complete exclusion must pass for all 36 pairs.

### Exact kernel support and a rank-sensitive twirl

For deficient Fourier sectors the verifier also attempts to determine which coordinates of a solution can be nonzero. Gaussian back-substitution on its selected independent rows over the seven-element field gives one vector for each free coordinate. Lift zero to zero and each nonzero coefficient to the unique sixth root having that residue. Check each lift against all the selected rows in its sector. The check uses the prime 1,000,000,009 and a primitive sixth root there. Each complex entry of a sampled row is a sum of 216 sixth roots. Its scalar product with a proposed lift therefore has complex absolute value at most $144\cdot216$. If its large-field image vanishes, its Eisenstein integer norm is divisible by the prime yet is smaller than it, and so the scalar product is exactly zero. Each verified lifted basis has independent free coordinates and the modular pivots already prove the corresponding lower bound on complex rank. The basis therefore spans the full complex kernel of those selected rows. If a lift fails, keep the entire sector as potentially active.

Subtract an identity multiple from the sector-zero lifts, and collect every potentially active coordinate $(f,a,b,\delta)$ of the remaining parts. Search for a unitary on the fused pair which translates its two trits by t, phases them by the character s, and applies phase $\omega^{p_b}$ on each of the four bit labels b. Its conjugation multiplies each Fourier coordinate by
$$
\omega^{f\cdot t-s\cdot\delta+p_b-p_a}.
$$
This follows from the definition of the coefficient as the Fourier transform in z of the entry with row $(b,z)$ and column $(a,z+\delta)$. Enumerate all $t,s\in\mathbb F_3^2$ and all four bit phases with $p_0=0$. If the exponent is nonzero for every potentially active coordinate, averaging the effect over the first three powers of the unitary gives a scalar identity. A nonzero positive effect gives a nonzero scalar by its trace. The rank of that average is at most three times the rank of the original effect. Thus a successful twirl excludes every effect of rank less than twelve, including any possible six-dimensional fusion. This argument uses only certified linear equations and the common unitary conjugation of the retained rows.

Two further checks use the two binary digits of the fused pair. Expand each lifted vector's four-by-four bit matrix in the binary Pauli basis separately at each $f,\delta$. Each Walsh coefficient is a signed sum of at most four roots, so the same large prime certifies its vanishing. If every nonscalar term anticommutes with at least one of two binary Paulis, averaging the four associated conjugations gives a nonzero scalar identity and forces rank at least nine. Alternatively, if all potentially active entries with $a=b$ have $f=\delta=0$, then each principal block obtained by fixing a binary label is a scalar nine-by-nine matrix on the trits. Positivity and nonzero trace make at least one block nonzero, again forcing rank at least nine.

With the stated search budget the full-span, translation and binary tests together exclude all 36 fusion pairs of each curve, including the special angles. The published continuous-family AME property also validates the product-filter argument at each angle.
