"""Verify normalized anchors from their signed rows and extract both directions."""
import sys


def ratio(a, b):
    # Polynomials over F_5, constant first, normalized to constant 1.
    def divmod5(left, right):
        v = list(left)
        q = [0]*max(0, len(left)-len(right)+1)
        inv = pow(right[-1], -1, 5)
        while len(v) >= len(right):
            j = len(v)-len(right)
            t = q[j] = (v[-1]*inv) % 5
            for k, x in enumerate(right):
                v[j+k] = (v[j+k]-x*t) % 5
            while v and not v[-1]:
                v.pop()
        return q, v

    x, y = a, b
    while y:
        x, y = y, divmod5(x, y)[1]
    p, r = divmod5(a, x)
    q, s = divmod5(b, x)
    assert not (r or s) and p[0] == q[0]
    u = pow(p[0], -1, 5)
    return tuple("".join(str(v*u % 5) for v in t) for t in (p, q))


def read(lines):
    seen = set()
    results = set()
    for line in lines:
        x, y = line.split()
        assert (x, y) not in seen
        seen.add((x, y))
        assert 10 <= len(x) == len(y) <= 34
        assert x[0] == y[0] == x[-1] == "1" and y[-1] == "4"
        assert set(x+y) <= set("014")
        assert sum(c != "0" for c in x+y) == 20
        a, b = list(map(int, x)), list(map(int, y))
        for i in range(len(a)):
            assert sum(u*v for t in (a, b) for u, v in zip(t, t[i:])) % 5 == 0
        p, q = ratio(a, b)
        assert len(p) == len(q) and p[0] == q[0] == "1"
        assert {p[-1], q[-1]} == {"2", "3"}
        assert all((int(v)*int(q[-1])-int(w)) % 5 == 0 for v, w in zip(p, q[::-1]))
        results.update(((p, q), (q, p)))
    print("anchors", len(seen), "directions", len(results), file=sys.stderr)
    return sorted(results)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("run without -O")
    for u, v in read(sys.stdin):
        print(u, v)
