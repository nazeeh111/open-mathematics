"""Selected order-eight, -sixteen and -thirty-two subgroup tests."""

from random import Random
from search import Full, run, mul, here
from sylow import rank_two


def subgroup(F, gs, max_n):
    e = F.B.group[0]
    H = [e]
    seen = {e}
    for g in H:
        for s in gs:
            y = mul(g, s)
            if y not in seen:
                seen.add(y)
                H.append(y)
                if len(H) > max_n:
                    return []
    return H


def suite():
    F = Full()
    B = F.B
    g = F.quotient("xaad")
    e = B.group[0]
    rng = Random(2049)
    choices = list(range(len(B.group)))
    rng.shuffle(choices)
    test = []
    for i in choices:
        h = B.group[i]
        # Start with two-elements. C3/C5 complements may be added separately.
        if mul(mul(h, h), mul(h, h)) != e:
            continue
        if mul(g, h) == e:
            continue
        H = subgroup(F, (g, h), 32)
        if not H:
            continue
        o4 = sum(mul(x, x) != e and mul(mul(x, x), mul(x, x)) == e for x in H)
        if o4 < 4:
            continue
        good = sum(x[1] == 65 and rank_two(x[0]) for x in H)
        sig = (len(H), mul(g, h) == mul(h, g), o4, good)
        if sum(s == sig for s, i in test) < 2:
            test.append((sig, i))
    test.sort(key=lambda item: item[0][0])
    print("suite candidates", len(test), flush=True)
    cases = [("xaad", B.word_at(1500), "specified C4xC2")]
    for s, i in test:
        if s[0] <= 16:
            cases.append(("xaad", B.word_at(i), str(s)))
    # Include arbitrary changes of lifts by honest global relation words.
    for j, (u, v, s) in enumerate(cases[:10]):
        cases.append(
            (
                B.chord_loop(1 + 173 * j) + u,
                v + B.chord_loop(3 + 277 * j),
                s + " shifted",
            )
        )
    for s, i in test:
        if s[0] > 16:
            cases.append(("xaad", B.word_at(i), str(s)))
    for j, (u, v, s) in enumerate(cases):
        result = run(F, (u, v), 32, here / "witness.json")
        print(j, s, u, v, result[:5], flush=True)
        if result[-1]:
            return


if __name__ == "__main__":
    suite()
