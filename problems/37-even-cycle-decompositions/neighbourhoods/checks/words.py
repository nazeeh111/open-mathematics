"""Read the displayed matrices and words from the article and check the local certificate."""
from itertools import product
from pathlib import Path
import re

P = 53
ONE = (1, 0, 0, 1)


def prove(yes, msg):
    if not yes:
        raise ValueError(msg)


def scale(entries):
    first = next((x % P for x in entries if x % P), None)
    prove(first is not None, "zero matrix")
    k = pow(first, -1, P)
    return tuple(x*k % P for x in entries)


def multiply(u, v):
    a,b,c,d = u
    e,f,g,h = v
    return scale((a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))


def divide(u, v):
    a,b,c,d = u
    return multiply((d,-b,-c,a), v)


def read(text):
    pairs = re.findall(r"\\pair\{([0-9]+)\}\{([0-9]+)\}", text)
    generators = tuple((1, int(a), int(b), P-1) for a,b in pairs)
    labels = re.findall(r"\\word\{([0123]+)\}", text)
    prove(len(generators) == 4 and len(labels) == 4, "matrix or word count")
    return generators, labels


def check(text):
    gs, labels = read(text)

    def path(word, start=ONE):
        xs = [start]
        for symbol in word:
            xs.append(multiply(xs[-1], gs[int(symbol)]))
        return xs

    squares = {k*k % P for k in range(P)}
    for g in gs:
        a,b,c,d = g
        prove((a*d-b*c) % P not in squares, "determinant")
        prove(multiply(g, g) == ONE and g != ONE, "involution")
    targets = [(1,1,0,1), (0,1,P-1,0), (1,0,0,3)]
    for w, y in zip(labels[:3], targets):
        prove(path(w)[-1] == y, "generating word")
    prove(3 not in squares, "diagonal index")

    # Enumerate by length. Different strings must have different products.
    seen = {ONE}
    layer = [(ONE, -1)]
    short = None
    for i in range(1,8):
        nxt = []
        for u, last in layer:
            for j, g in enumerate(gs):
                if last != j:
                    w = multiply(u, g)
                    prove(w not in seen, "relation of length at most fourteen")
                    seen.add(w)
                    nxt.append((w,j))
        if i == 5:
            short = seen.copy()
        layer = nxt
    prove(len(seen) == 4373 and len(short) == 485, "sphere counts")
    for a,b in ((0,1),(2,3)):
        c = path((str(a)+str(b))*27)
        prove(c[0] == c[-1] and len(set(c[:-1])) == 54, "alternating circuit")
    c = path("01"*27)
    marked = [(c[i],c[i+1]) for i in (0,7,14)]
    checked = 0
    for i, m in enumerate(marked):
        for n in marked[:i]:
            for x,y in product(m,n):
                prove(divide(x,y) not in short, "distance below six")
                checked += 1
    z = path(labels[3], gs[2])
    prove(len(z) == 17 and z[0] == z[-1] and len(set(z)) == 16, "girth witness")
    for x,y in zip(z,z[1:]):
        prove(all({x,y} != {a,b} for a,b in marked), "removed edge on witness")
    prove(checked == 12, "distance comparisons")
    return len(seen), len(short), checked


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    source = root/"example.tex"
    if not source.is_file() and root.parent.name == "anc":
        source = root.parents[1]/"example.tex"
    report = source.read_text()
    print("Reduced words through seven and five, distance comparisons", *check(report))
    gs, words = read(report)
    bad = [report.replace(words[0], "0000", 1), report.replace(words[-1], "0123", 1),
           report.replace(r"\pair{22}{29}", r"\pair{24}{31}", 1)]
    for trial in bad:
        try:
            check(trial)
        except ValueError:
            continue
        raise AssertionError("damaged certificate accepted")
    print("PASS three rejected mutations")
