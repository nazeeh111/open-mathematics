"""Apply simultaneous point exchanges, without trusting the search."""
from refine import factor, weight, far, side, check, physical


def change(row, fields):
    it = iter(fields)
    t = next(it)

    def read_set():
        n = next(it)
        data = {next(it) for _ in range(n)}
        check(len(data)==n, "repeated input")
        return data

    old, fresh = read_set(), read_set()
    check(old <= set(row[t]) and not fresh.intersection(row[t]) and fresh, "wrong target")
    chosen = list(row)
    cut = []
    for j, f in enumerate(row):
        if j == t:
            continue
        g = read_set()
        check(g and g <= set(f), "wrong context")
        if old and len(g) < len(f):
            cut.append((*chosen[:j], factor(set(f)-g), *chosen[j+1:]))
        chosen[j] = factor(g)
    check(next(it,None) is None, "extra input")
    if old:
        chosen[t] = factor((set(row[t])-old)|fresh)
    else:
        chosen[t] = factor(fresh)
        cut.append(row)
    physical(chosen[t])
    cut.append(tuple(chosen))
    chosen[t] = factor(fresh)
    return cut, tuple(chosen)


def improve(rows, moves):
    proposals = []
    for line in moves:
        index, *fields = map(int, line.split())
        cut, fresh = change(rows[index], fields)
        j, q = weight(rows[index])
        a, b = side(cut)
        check(28*(a-j)+b-q > 0, "nonimproving change")
        proposals.append((28*(a-j)+b-q, index, fresh, cut))
    chosen, insertions = {}, []
    for _, i, fresh, cut in sorted(proposals, key=lambda p:-p[0]):
        if i in chosen:
            continue
        if all(any(far(a,b) for a,b in zip(fresh,w,strict=True)) for w in insertions):
            chosen[i] = cut
            insertions.append(fresh)
    return [v for i,w in enumerate(rows) for v in chosen.get(i,[w])], len(chosen)
