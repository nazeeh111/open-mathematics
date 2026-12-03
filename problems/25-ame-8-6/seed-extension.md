# Can a seven-party state be a branch of an AME(8,6)?

Measuring one site of an AME(8,6) in any orthonormal basis gives each outcome with probability 1/6. Write its normalized conditional vectors as $v_i$. Taking matrix entries of the four-site identity gives, for every operator $E$ on any triple,
$$
\langle v_i,E v_j\rangle=\delta_{ij}\operatorname{Tr}(E)/216.
$$
Conversely six vectors obeying these identities purify to the desired normalized tensor by summing $|i\rangle v_i/\sqrt{6}$. The equations give every cut containing the distinguished site. The complementary reductions have identical spectra by purity.

## A probability obstruction

Split each remaining six-level site into a qubit and a qutrit. The Steane simplex subgroup has three independent binary X checks. Each of the seven nonidentity products has weight four (the generators have bit masks 29, 39 and 78). Hence every such product has zero expectation in the parent, by the four-site marginal identities. The joint positive eigenspace projector is the average of the eight products, so its probability is exactly 1/8. This projector contains the Steane code tensored with the full ternary space. For any conditional vector, positivity of the other five terms in the mixture bounds its probability in the projector by $6/8=3/4$. In particular no normalized vector supported in that code can be a branch, for arbitrary complex coefficients and arbitrary local identifications. A [syndrome enumeration](seed_syndrome.md) also excludes exact support in every two-dimensional binary stabilizer eigenspace.

## Error span of the published seven-party construction

A stronger question asks whether a specified branch admits even one compatible partner. Such a partner must be orthogonal to the span of all triple errors applied to the seed. For the dimension-six instance of equation (31), this span has dimension $6^7=279936$. [Shi, Zhang, Zhao and Li](https://arxiv.org/html/2608.01011v1)

In binary coordinates the two logicals are uniform translates of the simplex code $C$ by zero and by the all-ones vector. In ternary coordinates their partners are graph states $|G\rangle$ and $Z^c|G\rangle$, with graph the complement of the seven-cycle and $c=(1,2,1,0,0,0,0)$. Use an orthonormal product basis indexed by a binary coset, a character of $C$, and a ternary graph character. The shift and phase components of a binary error are $u,v$, and the ternary ones are $a,b$. Its first endpoint has coset $u+C$, character given by $v$ restricted to $C$, and graph label $b-Ga$. The second endpoint adds the logical coset and the character $c$. Using a linear coset section containing the all-ones vector, their relative phase is the original phase times $(-1)^{|v|}\exp(-2\pi i a\cdot c/3)$. Two errors on the same edge with distinct phase ratios therefore isolate both basis vectors. On every occupied edge, knowing one endpoint then isolates the other.

The exact enumeration isolates 279924 basis vectors immediately and all 279936 by propagation. The same calculation works for all 128 admissible selectors for this graph. Independently, grouping errors just by binary phase parity suffices for all 6784 same-basis selectors across the two ternary stabilizer classes and their relative Fano placements. Opposite signs times cube roots always differ. The [distinct-basis calculation](seed_pair.md) covers another 896 cases. The [Pauli translate test](seed_words.md) supplies a narrower check. A [different seed](seed_closure.md) attains a code dimension of two. The unrestricted six-dimensional code remains open.

## Reproduce

Run from this directory. The checked-in selector table suffices for both error-span tests. To regenerate it, supply the downloaded archive selfdualcodes3.txt.bz2 from [Danielsen's database](https://www.codetables.de/larsed/nonbinary/). The generator reads its first 524288 compressed bytes, which contain all 121 length-seven records.

```sh
python3 seed_catalogue.py selfdualcodes3.txt.bz2 --output /tmp/ame25-inputs.txt
cmp seed_inputs.txt /tmp/ame25-inputs.txt
c++ -O3 -std=c++17 seed_extension.cpp -o /tmp/ame25-extension
/tmp/ame25-extension
python3 seed_family.py
```
