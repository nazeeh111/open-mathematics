# Rasmussen invariant on the selected band targets

[check.py](check.py) runs Khoca 1.5 over the rationals with Lee algebra
$\mathbb Q[X]/(X^2-1)$ on each of the 54 fixed diagrams in
[bands/candidates](../bands/candidates/). The two surviving quantum
gradings in homological degree zero differ by two. Their mean is the
Rasmussen invariant in the package's convention. The script checks the
trefoil and stevedore controls first.

Every selected diagram gives zero. Thus the ordinary rational Rasmussen
bound gives no further exclusions on *these representatives*. Other knots
can share their approximate volumes. The result makes no assertion of
sliceness. [Results by input filename](results.txt) ·
[Khoca](https://github.com/LLewark/khoca) ·
[Rasmussen](https://arxiv.org/abs/math/0402131)

Run `python check.py` with Python 3.12, khoca 1.5, py 1.11.0 and
spherogram 2.4.1.
