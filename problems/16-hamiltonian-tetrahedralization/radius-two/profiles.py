"""Path covers on two layers of a triangulated sphere. Use Python 3.10+."""
from dataclasses import dataclass
from functools import lru_cache
from itertools import product


def codes(words):
    return frozenset(words.split())


# Number the ports pa, pb, ra, rb on X, and pa, pb, ya, zb, yz on Y.
# The pairs in a word are consecutive. Thus 0213 denotes 02 and 13.
TRIANGLE = codes("01 02 12")
EMPTY = codes("01 23 0123") | {""}
ONE = codes("02 03 12 13 0123")
FULL = codes("01 02 03 12 13 23 0123 0213")
LEAF = codes("23 24 34 0123 0124 0134")
SIDE = (EMPTY, ONE, FULL)


def trace(out, pairs):
    """Join the local paths. Require a path at every used component."""
    adj = {}
    for a, b in pairs:
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    for i, ns in adj.items():
        if len(ns) != (1 if i in out else 2):
            return None
    todo = set(adj)
    result = ""
    for a in out:
        if a not in todo:
            continue
        v, w = a, adj[a][0]
        todo.remove(v)
        while w not in out:
            todo.remove(w)
            u, t = adj[w]
            v, w = w, t if v == u else u
        todo.remove(w)
        result += str(out.index(a)) + str(out.index(w))
    # Exactly the unused closed components are now left.
    if todo or not result:
        return None
    return result


@lru_cache(None)
def atomic(out, choices):
    pairs = []
    for labels, word in choices:
        for i in range(0, len(word), 2):
            pairs.append((labels[int(word[i])], labels[int(word[i+1])]))
    return trace(out, pairs)


@lru_cache(None)
def glue(out, *pieces):
    result = set()
    # A common label is one and the same interface, not a free end.
    for choices in product(*[[(s, w) for w in table] for s, table in pieces]):
        value = atomic(out, choices)
        if value is not None:
            result.add(value)
    return frozenset(result)


@lru_cache(None)
def reflected(S):
    def reverse(code):
        t = code.translate(str.maketrans("01234", "10324"))
        return "".join(sorted("".join(sorted(t[i:i+2])) for i in range(0, len(t), 2)))
    return frozenset(reverse(w) for w in S)


@dataclass(frozen=True)
class State:
    width: int  # 0, 1 or at least 2
    profile: frozenset
    left: frozenset   # covers available for the second wheel rule
    right: frozenset  # in reflected coordinates


L = State(0, LEAF, frozenset(), frozenset())


def chain(S, T):
    if S == T == ONE:
        return FULL  # two single columns, forming a wheel
    return glue("ABCD", ("AUCV", S), ("UBVD", T))


def close(S, Y):
    return glue("ABCD", ("AULV", S), ("UBVDR", Y.profile), ("LRC", TRIANGLE))


def wheel(S, Y):
    return glue("ABCDH", ("AKJQ", S), ("KBQDW", Y), ("CJHW", FULL))


def combine(I, S, J):
    if I == L and S == EMPTY and J == L:
        raise ValueError("interior site of degree three")
    m = glue("ABCDH", ("AUCVr", I.profile), ("UuVv", S),
             ("uBvDs", J.profile), ("rsH", TRIANGLE))
    if I == J == L and S == ONE:
        m |= glue("ABCDH", ("aDCH", FULL), ("ABa", TRIANGLE))
    if S == EMPTY:
        if I == L:
            m |= J.left
        if J == L:
            m |= reflected(I.right)
    left = wheel(S, J.profile) if I == L else frozenset()
    right = wheel(S, reflected(I.profile)) if J == L else frozenset()
    return State(min(2, I.width + SIDE.index(S) + J.width), m, left, right)


def end_bands(S, Y, T):
    return glue("ABCDH", ("AtCv", S), ("twvuH", Y.profile), ("wBuD", T))



def alphabet(n):
    from itertools import combinations
    menu = "01234"[:n]
    for a, b in combinations(menu, 2):
        yield a+b
    for a, b, c, d in combinations(menu, 4):
        yield a+b+c+d
        yield a+c+b+d
        yield a+d+b+c


def mask(data, n=5):
    order = tuple(alphabet(n))
    assert data <= frozenset(order)
    return sum(1 << order.index(code) for code in data)


def verify():
    for s, t in product(SIDE[1:], repeat=2):
        assert chain(s, t) == FULL
    for s in SIDE[1:]:
        assert close(s, L) == (ONE if s == ONE else FULL)
    states = [L]
    triples = roots = 0
    for i, Y in enumerate(states):
        for j, Z in enumerate(states[:i+1]):
            directions = [(Y, Z)] if i == j else [(Y, Z), (Z, Y)]
            for I, J in directions:
                for S in SIDE:
                    if I == J == L and S == EMPTY:
                        continue
                    triples += 1
                    out = combine(I, S, J)
                    if out not in states:
                        states.append(out)
                    for k, T in enumerate(SIDE):
                        if T == EMPTY and I == L:
                            continue
                        roots += 1
                        expected = ONE if out.width+k == 1 else FULL
                        assert close(T, out) == expected
    counts = {}
    for Y in states:
        for S, T in product(SIDE, repeat=2):
            if Y == L and S == T == EMPTY:
                continue
            s = end_bands(S, Y, T)
            lower = [w for w in s if len(w) == 2 and w[0] in "01" and w[1] in "234"]
            assert lower
            counts[len(lower)] = counts.get(len(lower), 0)+1
    print("Y states", len(states), "productions", triples, "X tests", roots)
    print("End-band choices by number of admissible upper-to-lower pairs", counts)
    for i, s in enumerate(states):
        print(i, s.width, mask(s.profile), mask(s.left), mask(s.right))


if __name__ == "__main__":
    verify()
