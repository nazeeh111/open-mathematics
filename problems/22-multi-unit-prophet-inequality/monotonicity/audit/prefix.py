"""Test the shared conditional probability in the two-slot example.

This deliberately small tree tests the shortening operation in Section 2
of monotonicity.tex. It checks conditional probabilities and real draw
counts only. The tree is a local example, with no claim of calibration
or optimality.
"""
from fractions import Fraction as Q


def require(condition, where):
    if not condition:
        raise ValueError(where)


a, h = Q(1, 4), Q(3, 4)  # selection, rejection
# For each virtual prefix give the probability of skipping if pending,
# then the real selection cutoffs if pending and if already done.
# A dash (None) means that the corresponding real draw is impossible.
rule = {
    "":   (Q(3, 8), Q(2, 5), None),
    "S":  (Q(3, 8), Q(2, 5), None),
    "R":  (Q(3, 4), Q(2, 3), Q(1, 3)),
    "SR": (Q(3, 4), Q(2, 3), Q(1, 3)),
    "RS": (Q(1), None, Q(3, 8)),
}


def run(policy):
    # A state is (probability mass, skip still due, real draws used).
    paths = {"": [(Q(1), True, 0)]}
    debt = {}
    final = Q(0)
    for word in ("", "S", "R", "SS", "SR", "RS", "RR",
                 "SRS", "SRR", "RSS", "RSR"):
        states = paths[word]
        j, b = 2 - word.count("S"), 2 - word.count("R")
        total = sum(p for p, _, _ in states)
        require(total == a**(2-j) * h**(2-b), ("virtual mass", word))
        y = 2 * sum(p for p, due, _ in states if due) / total
        debt[word] = y
        for p, due, draws in states:
            require(draws == len(word) - int(not due), ("draws", word))
            if not j or not b:
                # Omit a final position if the deletion is still pending.
                # An omitted mandatory selection can leave one slot unused.
                require(draws + j + b - int(due) == 3, ("boundary", word))
                final += p
                continue
            skip, waiting, done = policy[word]
            if due:
                paths.setdefault(word + "R", []).append((p*skip, False, draws))
                p *= 1 - skip
            if p:
                q = waiting if due else done
                require(q is not None and 0 <= q <= 1, ("cutoff", word))
                for action, chance in (("S", q), ("R", 1-q)):
                    paths.setdefault(word+action, []).append((p*chance, due, draws+1))
    require(final == 1, "terminal mass")
    for word, (skip, _, _) in policy.items():
        y, w, z = (debt[word+t] for t in ("", "S", "R"))
        require(skip*y == min(h, y), ("pending skip", word))
        if y < h:
            require(w == z == 0, ("clipping", word))
        else:
            require(y == a*w + h*(1+z) and z == (w/2)**2, ("split", word))
    return {word: debt[word]/2 for word in policy}


def main():
    due = run(rule)
    require((due["SR"], due["RS"]) == (Q(1, 2), Q(1, 3)), "shared cell")
    for word in ("SR", "RS"):
        print(word, "pending", due[word], "skip if pending", rule[word][0])
    for source, target in (("RS", "SR"), ("SR", "RS")):
        changed = {**rule, target: rule[source]}
        try:
            run(changed)
        except ValueError as exc:
            require(exc.args[0] == ("virtual mass", target+"S"), exc.args)
        else:
            raise ValueError("substituted continuation passed")
    print("All five decisions and six boundary histories passed.")
    print("Substituting the other history's continuation failed in both directions.")


if __name__ == "__main__":
    main()
