# Mixed actions on two generator orbits

Let the affine quotient act on a disjoint union with a natural 16-point first-column orbit. This directory tests four choices for the second orbit. Each test uses the free class-two exponent-eight kernel on the union, with the indicated permutation or signed permutation action. Impose eighth power one on lifts of all quotient 2-elements outside the invertible translations.

| Second orbit | Total points | Mixed origin pairs tested | Verified expression sizes |
| --- | ---: | --- | --- |
| Other column, with five line colors | 96 | Three at determinant one | 3,189, 3,173, 3,200 |
| Other column, with six colors from the cosets of a dihedral subgroup of order ten | 112 | Two at determinant one | 4,428, 4,457 |
| Same six-color orbit with signed transport | 112 | Two at determinant one | 4,439, 4,480 |
| Twisted 80-point spread | 96 | Three at determinant one, three at determinant ω | 3,368, 110, 3,303 and 3,261, 3,264, 3,254 |

**Every lift of an invertible translation has eighth power one in these four actions.** The [separate verifier (by the author)](verify.py) checks each mixed-origin expression by direct collection of signed words in the full action. The rest of the deduction uses the action symmetries and the quadratic scaled power formula.

## From mixed origins to all words

Both component actions have singular replacements for one-block words in the colored-column cases. Choose the singular translation with the required column and with the other column zero. This translation agrees with the good translation on the whole component, including its color and sign. For the twisted 80-point component, the [standalone spread calculation](../lines80/README.md) proves the identity on every word.

In the colored-column actions the two translations can be specified independently, so a single translation moves an arbitrary pair of points, one from each component, to the two origins of their respective fibers. In the twisted case the translation stabilizer of the first component consists of matrices with zero first column. Its intersection with the twisted stabilizer at the first line is zero, since the first column determines both variables of the twisted stabilizer. Left multiplication preserves the zero-first-column condition and carries the twisted stabilizers into one another. The two order-sixteen stabilizers are therefore complementary in the binary translation space, and a single translation again specifies the two points independently. These translations commute with the good translation.

For the colored-column actions, right multiplication of translation matrices by invertible diagonal matrices rescales each column and preserves the colors and signs. Together with determinant-one left multiplication it normalizes every invertible shift to the identity. At the identity, the diagonal subgroup of order three can act simultaneously on the left and by its inverse on the right, fixing the shift. Its five line colors split into two fixed lines and an orbit of size three. Its six coset colors split into two orbits of size three, since the dihedral subgroup has no element of order three. For the twisted spread, use the determinant-one right diagonals, which preserve both components. Normalize the shift by determinant-one left multiplication to the identity or to the diagonal matrix with entries ω and 1. Frobenius preserves the twisted spread and sends determinant ω to determinant ω². The same diagonal subgroup gives three color classes at either diagonal shift.

Each mixed pair is thus represented by a verified origin pair, up to possible sign changes and a central commutator from reordering its generators. For an order-two shift, central commutators have zero contribution to the eighth power. For each shift the scaled coordinate vector is a quadratic polynomial in the ordered generator exponents. One-block laws kill all single-variable and same-component terms. The mixed-origin law with each exponent one kills the corresponding mixed coefficient. A change of exponent sign only multiplies such a coefficient by a unit. This proves the assertion for arbitrary kernel words. [Scaled power formula](../../../split-power-scaling.md)

## The signed action

For the six colors, choose a section of the left cosets of the order-ten normalizer of the cyclic subgroup of order five in the complement. Multiplying a section element on the left by a complement matrix gives a new section element times a transport in the normalizer. The sign is plus if the transport lies in the cyclic subgroup and minus otherwise. It affects the second orbit only. The verifier checks the sign composition identity on all complement pairs and all six colors. It then collects actual signed generator letters. The central commutator and shear coefficients are doubled, so signs do not change their parity. In the scaled formula the unit exponents 1 and 5 are plus, and 3 and 7 are minus, because all coefficients are reduced modulo four.

## Replay

Artifacts [model 5](model-5.json), [model 6](model-6.json), [model 7](model-7.json), and [model 0](model-0.json) correspond to the table order. A key gives the encoded translation and the zero-based origin color. Each certificate term lists its coefficient modulo four, the row tag, the translation and complement elements, and the two generator indices. The first component uses point labels 0 through 15. The other labels follow in color order and then point order within each color.

Run from this directory.

```sh
python3 -B verify.py
python3 -B search.py 5
python3 -B search.py 6
python3 -B search.py 7
python3 -B search.py 0
```
