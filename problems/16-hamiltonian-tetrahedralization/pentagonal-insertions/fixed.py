"""Small joins, including the capped and peeled pentagons. Python 3.10+."""

def catalogue(order):
    """All nonempty pairings with no interlacing in this cyclic order."""
    def gen(remaining):
        if not remaining:
            yield ""
            return
        yield from gen(remaining[1:])
        for j in range(1, len(remaining)):
            for x in gen(remaining[1:j]):
                for y in gen(remaining[j+1:]):
                    yield remaining[0]+remaining[j]+x+y

    def canonical(w):
        return "".join(sorted("".join(sorted(p)) for p in zip(w[::2],w[1::2])))

    return {canonical(w) for w in gen(order) if w}


def splice(state, ports, word):
    """One open path per pair in the state and * for each closed component."""
    pieces = list(state)
    for u, v in zip(word[::2], word[1::2]):
        a, b = ports[int(u)], ports[int(v)]
        for path in pieces.copy():
            if a in path and b in path:
                pieces.remove(path)
                pieces.append("*")
                break
            if a in path:
                pieces.remove(path)
                a, = set(path) - {a}
            if b in path:
                pieces.remove(path)
                b, = set(path) - {b}
        else:
            pieces.append("".join(sorted((a,b))))
    return tuple(sorted(pieces))


def join(output, *parts, cycle=False):
    """Each inner contact must be used twice or be unused. Reject any extra cycle."""
    all_names = "".join(s for s,_ in parts)
    assert set(output) <= set(all_names)
    assert all(all_names.count(c) == (1 if c in output else 2) for c in all_names)
    states = {()}
    for i, (labels, choices) in enumerate(parts):
        live = set(output + ("*" if cycle else "") +
                   "".join(l for l, _ in parts[i+1:]))
        states = {s for old in states for w in choices
                  if set("".join(s := splice(old, labels, w))) <= live}
    if cycle:
        assert ("*",) in states
    answers = set()
    for state in states:
        if set("".join(state)) <= set(output):
            edges = [sorted(str(output.index(c)) for c in part) for part in state]
            answers.add("".join("".join(e) for e in sorted(edges)))
    return answers


T = catalogue("012")
W = catalogue("02431")
F = catalogue("01234")
Q = catalogue("0231")
wire = {"", "01"}
X = [join("ABCD", ("AB",wire), ("CD",wire)),
     join("ABCD", ("ABu",T), ("CDu",T))]
L = join("ABCDE", ("AB",wire), ("CDE",T))


def fixed():
    assert len(T) == 3 and len(Q) == 8 and len(W) == len(F) == 20
    assert X == [{"", "01", "23", "0123"}, {"02","03","12","13","0123"}]
    assert L == {"23","24","34","0123","0124","0134"} and L < W
    # D is the top cell and a full pentagon. Its code agrees with the
    # six-port lexicographic catalogue used by the larger checker.
    d = join("ABCDEF", ("BCFEz",F), ("ADz",T))
    seq = [""] + sorted(catalogue("012543"))
    assert len(d) == 32 and sum(1 << seq.index(w) for w in d) == 1016477561890354
    # Restore two triangles removed at a corner of a narrow excursion.
    assert join("ABCDE", ("uBCDv",F), ("Auw",T), ("Evw",T)) == F
    for x in X:
        # A red split with at least one positive side.
        for y,z in ((L,W),(W,L),(W,W)):
            assert join("ABCDE", ("AqCtu",y), ("qstr",x),
                        ("sBrDv",z), ("uvE",T)) == W
        # Reach a selected red R through one red chord.
        assert join("ABCDE", ("CEkht",F), ("Agt",T), ("glhj",x),
                    ("lBjDk",W)) == W
        # Remove the column at a green edge and retain the long side.
        assert join("ABCD", ("AULV",x), ("UBVDR",W), ("LRC",T)) == Q
        for y in X:
            # One green and two reds.
            assert join("ABC", ("uaAx",x), ("abxyC",W), ("buyB",y)) == T
            # Selected R next to a temporarily removed green column.
            parts = (("qvarB",W), ("vwrb",x), ("whbcC",W), ("hdcD",y))
            assert join("pqAa", *parts, ("pdE",T), ("ABCDE",F)) == Q
            for z in X:
                # A red R opening, or a selected R under an absent top.
                with_column = (("pqAa",z), *parts)
                assert join("ABCDE", *with_column, ("pdE",T)) == F
                assert join("pdE", *with_column, ("ABCDE",F), cycle=True) == T
                # Three reds, after weakening two of the patches to L.
                assert join("ABC", ("xyzwA",W), ("yuwh",x), ("uvhlB",L),
                            ("vrlf",y), ("rnfkC",L), ("nxkz",z)) == T
    for names in ("ABxy", "xyAB"):
        assert join("ABC", (names,Q), ("xyC",T), cycle=True) == T
    print("Fixed joins, pentagonal alphabet and small cycle tests passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    fixed()
