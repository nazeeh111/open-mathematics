# One extra form through rank fifteen over F₅

Let M be a list of nonzero vectors over F₅ of rank at most fifteen. If every sublist X contains at most 2 rank(X) + 1 labels, a linear functional is nonzero on all of M. Equivalently this holds for two independent lists and one further nonzero label.

The [preprint](../nowhere-zero.pdf) proves this in Section 12. The order-seventeen argument uses the rank-fourteen step and supplies the geometric restrictions on any first failure in rank fifteen.

1. In a 15+16 split the larger side has a single relation. If its weight is five, there is a five-circuit. For all eleven remaining weights, one common set of integer multipliers forces a positive dual weight-five count.
2. Fix such a circuit. Matroid union partitions the other 26 labels into a basis and eleven labels independent modulo its span. This gives a 15+11+5 split.
3. The last block cannot have primal weight one. Other dual relations of weight five or six meet it in at most one position. The three-block inequality gives at least 45 five-circuits, counting all four scalar multiples for each circuit.
4. Each point can be in at most seven five-circuits, because the four other points must be different each time. Thus at most 43 circuits can occur.

Run `python3 -I replay.py` and `python3 -I audit.py` in this directory. The second implementation constructs the character polynomials by multiplying linear factors and checks the rank inequalities separately. See the [verification scope](../verification.md).
