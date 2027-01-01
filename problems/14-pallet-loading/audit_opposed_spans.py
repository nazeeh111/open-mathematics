"""Check long opposed strips at all changes, without expanding spans."""

from opposed_rows import opposed_rows, opposed_spans


def need(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def side(a, b, low, label, count, top, H):
    """Runs of equal tiles. None denotes a completely free opening."""
    y = 0
    out = []
    for p, n in [(k, 1) for k in low] + [(label, count)] + [(k, 1) for k in top]:
        if p is None:
            h, w, r = a * b, 0, 0
        elif p < 0:
            h, w, r = b, a, ~p
        else:
            h, w, r = a, b, p
        need(n > 0 and (w == 0 or 0 <= r < w))
        out.append((y, y + h * n, w, h, r))
        y += h * n
    need(H == y)
    return out


def join(left, right, t):
    """Any tile crossing this cut must agree on its whole common y interval."""
    for y, z, w, h, p in left:
        for u, v, d, b, q in right:
            if max(y, u) >= min(z, v):
                continue
            L = bool(w and (t - p) % w)
            R = bool(d and (t - q) % d)
            if L or R:
                need(L and R and (w, h, p) == (d, b, q) and (y - u) % h == 0)


def check(a, b, D, left, right, start, end, small=False):
    spans = opposed_spans(a, b, D, left, right, start, end)
    need(spans is not None)
    H = a * b + sum(a if k >= 0 else b for k in left)
    k = sum(start)
    row = side(a, b, left[:k], None, 1, left[k:], H)
    x = 0
    for z in spans:
        need(z.lo == x and z.lo < z.hi <= D)
        now = side(a, b, z.bottom, z.label, z.copies, z.top, H)
        join(row, now, x)
        x = z.hi
        row = now
    k = sum(end)
    need(x == D)
    join(row, side(a, b, right[:k], None, 1, right[k:], H), D)
    if small:
        expanded = []
        for z in spans:
            expanded.extend([z.bottom + (z.label,) * z.copies + z.top] * (z.hi - z.lo))
        need(expanded == opposed_rows(a, b, D, left, right, start, end))
    return len(spans), max((z.copies for z in spans), default=0).bit_length()


def main():
    need(check(4, 5, 30, (-4, -2, -4, 0), (0, -4, -2, -4), (0, 2), (1, 1), True)[0] > 0)
    count = 0
    for k in (3, 10, 64, 2048, 8192):
        a, b = (1 << k) + 1, (1 << k) + 3
        P = a * b
        D = ((1 << k) + 1) * P
        examples = [
            ((-4, -2, -4, 0), (0, -4, -2, -4), (0, 2), (1, 1)),
            ((-1, 3, 1, 3), (3, 1, 3, -1), (1, 1), (2, 0)),
            ((-1, 1, -2, 0, 2), (1, 0, -1, 2, -2), (0, 1), (2, 0)),
        ]
        max_steps = 0
        largest = 0
        for L, R, X, Y in examples:
            u = sum(z >= 0 for z in L)
            v = len(L) - u

            def flip(z, u=u, v=v):
                return u - z[0], v - z[1]

            for data in ((L, R, X, Y), (L[::-1], R[::-1], flip(X), flip(Y))):
                n, bits = check(a, b, D, *data)
                max_steps = max(n, max_steps)
                largest = max(bits, largest)
                count += 1
        print(
            "D bits",
            D.bit_length(),
            "max spans",
            max_steps,
            "max multiplicity bits",
            largest,
        )
    need(opposed_spans(2, 3, 10, (-2, 2, 0), (2, 0, -2), (1, 1), (2, 0)) is None)
    print("PASS", count, "large positive joins")


if __name__ == "__main__":
    main()
