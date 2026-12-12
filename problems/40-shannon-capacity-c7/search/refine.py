"""Apply a batch of proposed moves and save an explicit, checkable code."""
import sys
import json
from functools import cache
from math import prod
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from replay import compress
from verify import (read, check, factor, physical, histogram, Grammar,
                    root_floor, verify, unpack)


@cache
def far(a, b):
    return not (physical(a)[0] & physical(b)[1])


def weight(row):
    stats = [histogram(f) for f in row]
    j = prod(map(len, row))
    q = j - prod(a+b+c for _, a, b, c in stats)
    q += (prod(a+b for _, a, b, _ in stats)-prod(a-b for _, a, b, _ in stats))//2
    return j, q


def side(rows):
    js, qs = zip(*(weight(w) for w in rows))
    return sum(js), sum(qs)


def change(row, fields):
    """First-failure partition of the complement of the chosen context."""
    t, x, y, *rest = fields
    chosen = list(row)
    it = iter(rest)
    cut = []
    for j, f in enumerate(row):
        if j == t:
            continue
        g = factor(next(it) for _ in range(next(it)))
        check(g and set(g) <= set(f), "context outside source")
        if len(g) < len(f) and y >= 0:
            cut.append((*chosen[:j], factor(set(f)-set(g)), *chosen[j+1:]))
        chosen[j] = g
    check(next(it, None) is None, "extra context")
    check(x not in row[t] and (y == -1 or y in row[t]), "wrong target")
    if y == -1:
        cut.append(row)
        chosen[t] = (x,)
    else:
        chosen[t] = factor((set(row[t]) - {y}) | {x})
    cut.append(tuple(chosen))
    chosen[t] = (x,)
    return cut, tuple(chosen)


def improve(rows, moves):
    proposals = []
    for line in moves:
        index, *fields = map(int, line.split())
        cut, fresh = change(rows[index], fields)
        j, q = weight(rows[index])
        a, b = side(cut)
        check(a >= j and b >= q and a+b > j+q, "nonimproving change")
        proposals.append((30*(a-j)+b-q, index, fresh, cut))
    chosen, insertions = {}, []
    for _, i, fresh, cut in sorted(proposals, key=lambda p: -p[0]):
        if i in chosen:
            continue
        if all(any(far(a, b) for a, b in zip(fresh, w, strict=True)) for w in insertions):
            chosen[i] = cut
            insertions.append(fresh)
    return [v for i, w in enumerate(rows) for v in chosen.get(i, [w])], len(chosen)


def encode(books):
    idx = {}
    out = {name: [[idx.setdefault(f, len(idx)) for f in row] for row in rows]
           for name, rows in books.items()}
    return dict(books=out, factors=list(idx))


def expand(doc):
    factors = [factor(f) for f in doc["factors"]]
    return {name: [tuple(factors[i] for i in w) for w in rows]
            for name, rows in doc["books"].items()}


def save(books, prior, out):
    s = {"2": (134753, 27512)}
    s.update((name, side(rows)) for name, rows in books.items())
    m = Grammar(s).mass
    cert = encode(books)
    cert.update(M=str(m), lower=root_floor(m))
    check(m**700 > int(prior["M"])**700, "no gain")
    compress(out, cert)
    print("New candidate", cert["lower"], len(cert["factors"]), flush=True)


def main():
    src, prefix, out = sys.argv[1:4]
    doc = read(src)
    books = expand(doc)
    for key, rows in list(books.items()):
        path = Path(prefix+key+".moves")
        if not path.exists() or not path.stat().st_size:
            continue
        with path.open() as f:
            improved, count = improve(rows, f)
        books[key] = improved
        diff = [a-b for a, b in zip(side(improved), side(rows))]
        print(key, len(rows), len(improved), count, "delta", *diff, flush=True)
    for key in list(books):
        if "," in key:
            common = key.split(",")[0]
            if all(a >= b for a, b in zip(side(books[common]), side(books[key]))):
                del books[key]
    save(books, doc, Path(out))


if __name__ == "__main__":
    main()
