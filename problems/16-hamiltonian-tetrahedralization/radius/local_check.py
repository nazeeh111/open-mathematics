"""Independent signed-face enumeration for the two eight-point examples.

A real filling must occur among the signed-boundary candidates. No assumption
of reachability by flips is used. A positive passage is checked by replay.py.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run without -O so that all checks are enabled.")


def orient(rows, face, tip):
    """Side sign in affine space after clearing positive denominators."""
    x,y,z,h = rows[tip]
    d = z+h

    def translate(q):
        i,j,k,h = rows[q]
        return d*i-(k+h)*x, d*j-(k+h)*y, d*k-(k+h)*z

    (a,b,c),(e,f,g),(i,j,k) = (translate(q) for q in face)
    value = a*(f*k-g*j)-b*(e*k-g*i)+c*(e*j-f*i)
    assert value
    return 1 if value>0 else -1


def word(xs):
    return "".join(sorted(xs))


def incidence(t,rows):
    return frozenset((word(set(t)-{x}),orient(rows,word(set(t)-{x}),x)) for x in t)


def candidates(rows):
    """Match the signed boundary, using at most one cell per oriented face."""
    cells = {word(t):incidence(word(t),rows) for t in combinations(rows,4)}
    assert len(cells)==70
    old = ["pabc","pbaX","pbXY","pbYw","pYXZ"]
    surface = Counter()
    for t in old:
        for f,a in cells[word(t)]:
            surface[f] += a
    boundary = {(f,a) for f,a in surface.items() if a}
    assert len(boundary)==12 and all(abs(a)==1 for _,a in boundary)
    choices = defaultdict(list)
    for t,faces in cells.items():
        if any((f,-a) in boundary for f,a in faces):
            continue
        for oriented in faces:
            choices[oriented].append(t)

    def extend(chosen,occupied,pending):
        if not pending:
            yield tuple(sorted(chosen))
            return
        # Every filling is face-connected. Each pending face must have an
        # owner of this sign, so branching on any one of them is exhaustive.
        face = min(pending,key=lambda f:(len(choices[f]),f))
        for t in choices[face]:
            if occupied & cells[t]:
                continue
            rest = pending-cells[t]
            for f,a in cells[t]:
                if (f,a) not in pending:
                    rest.add((f,-a))
            yield from extend(chosen+[t],occupied|cells[t],rest)

    return set(extend([],set(),boundary))


def admits_selection(cells):
    """Test degree two including contacts, with disconnected cycles allowed."""
    contacts = {word("paX"),word("pYw")}
    need = {t:2-sum(set(f)<=set(t) for f in contacts) for t in cells}
    adjacent = {a:{b for b in cells if len(set(a)&set(b))==3} for a in cells}

    def complete(todo):
        if not todo:
            return True
        f = min(todo,key=lambda x:(len(adjacent[x]&todo)-need[x],x))
        options = sorted(x for x in adjacent[f]&todo if need[x]>0)
        for neighbors in combinations(options,need[f]):
            for g in neighbors:
                need[g] -= 1
            if complete(todo-{f}):
                return True
            for g in neighbors:
                need[g] += 1
        return False

    return complete(set(cells))


def check():
    data = json.loads(Path(__file__).with_name("overlap.json").read_text())["g"]
    for positive in [False,True]:
        rows = {q:data[q] for q in "pabcXYZw"}
        if positive:
            rows["w"] = [7,-20,10,15]
        fillings = candidates(rows)
        marked = [a for a in fillings if admits_selection(a)]
        print(f"w = {rows['w']}. Signed-boundary candidates {len(fillings)}, "
              f"admitting the contacts {len(marked)}.")
        assert (len(fillings),len(marked)) == ((17,2) if positive else (9,0))
        if positive:
            order = "Xapw acpw bcpw abcw Xabw XYbw XYZw XZpw YZpw".split()
            assert tuple(sorted(map(word,order))) in marked


if __name__=="__main__":
    check()
