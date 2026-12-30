# Prices and weighted intervals for even short layers

The [paper](even-layers.pdf) proves four exact values. On a pallet of 97 by 26 with 5 by 6 tiles, the best single product of cell prices and the column relaxation both give 84. The row relaxation gives 1091/13. The placement relaxation gives 1173/14, and 83 whole tiles fit. Axis names always refer to rows parallel to the longer wall. The theorem concerns its stated family. Unmatched data receive no decision.

## Original requests

Run with Python 3.10 or later and the standard library.

~~~python
from fractions import Fraction
import even_layers as even

data = (97, 26, 5, 6, 84)
plan = even.recognize(*data)
bits = even.encode(*data, plan)
assert len(bits) == 14
assert even.read(*data, bits) == plan
assert even.verify(*data, plan)
assert plan.values == (84, Fraction(1091, 13), Fraction(1173, 14), 83)
assert plan.whole(82) == (90, 20, 5, 6)
assert even.decide(*data) is False
assert even.decide(97, 26, 5, 6, 83) is True
assert plan.price(0, 0, 97, 26) == Fraction(1173, 14)
assert plan.price(0, 0, 97, 26, single=True) == 84
~~~

The certificate proves a capacity. It is valid even for a request above capacity. To answer the original question, call the decision routine or compare the requested count with the last value. An affirmative request retains the first requested number of whole tiles. The weighted list is separate. It has three fixed-size blocks per layer and includes zero-weight entries so that one division locates any layer. All indices start at zero. Returned boxes use physical coordinates with exclusive upper ends.

## Reproduction

~~~sh
python3 -B even_layers.py
python3 -B audit_even_layers.py
~~~

The expanded checks on small inputs include a recurrence that inverts the interval lists directly, explicit row and column profiles, a cell sweep, containment and pairwise checks for every whole tile, all possible integer placement prices and corrupted certificates. The large examples test indexed queries without expanding either the board or the placements. The general proofs in the paper establish soundness and exactness on the whole family.

The source archive contains one TeX file, including its diagrams and references. Use three pdfLaTeX passes on the extracted source.
