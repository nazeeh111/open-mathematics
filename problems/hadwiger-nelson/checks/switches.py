"""Enumerate the outward and inward words in switches.md without numeric angles."""
from itertools import product
import json


def check(ok):
    if not ok:
        raise ArithmeticError("inconsistent switch certificate")


def canonical(w):
    def normalize(start, direction):
        names = {}
        return tuple(names.setdefault(w[(start+j*direction) % 6],len(names)) for j in range(6))
    return min(normalize(i,d) for i in range(6) for d in (1,-1))


def possibilities(c):
    return [set(range(4))-{c[j-1],c[j],c[(j+1)%6]} for j in range(6)]


def rays(c, d):
    # t labels the ray at 30 + 60t degrees. Intersections of hemispheres
    # have endpoints at these rays, or impose no restriction.
    R = [set(range(6)) for i in range(4)]
    for j in range(6):
        R[c[j]] &= {(j+h)%6 for h in (1,2,3,4)}
        R[d[j]] &= {(j+h)%6 for h in (4,5,0,1)}
    return R


def passes(R):
    # Nonempty for each label. Every open sector needs a label containing
    # both its bounding rays. The two rays span the minor sector.
    return all(R) and all(any({t,(t+1)%6} <= r for r in R) for t in range(6))


def text(w):
    return "".join(map(str,w))


def main():
    labels = range(4)
    words = sorted({canonical(w) for w in product(labels,repeat=6)
                    if max(w.count(i) for i in labels)<=2 and
                    all(w[j-1]!=w[j] for j in range(6))})
    table = {}
    survivors = []
    for c in words:
        choices = possibilities(c)
        table[text(c)] = dict(choices=[text(sorted(m)) for m in choices], survivors=[])
        for d in product(*choices):
            R = rays(c,d)
            if passes(R):
                table[text(c)]["survivors"].append(text(d))
                survivors.append((text(c),text(d),[text(sorted(r)) for r in R]))
    check(len(words)==6)
    check(survivors==[("010123","223301",["34","45","015","123"])])
    # At ray t=1 the only two candidate colours are the inward pair
    # assigned to the opposite directions 0 and 3.
    c,d,R = survivors[0]
    check({str(i) for i,r in enumerate(R) if "1" in r}=={d[0],d[3]})
    print(json.dumps(dict(table=table,survivors=survivors),indent=2))


if __name__ == "__main__":
    main()
