"""Construct the paired sorters and check the claimed values at their actual times."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
NETWORKS = HERE.parent / "networks"
# Input number m starts at one.
J = (None, 0, 2, 4, 5, 7, 7, 9, 9, 10, 10)


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def checked(n, rows):
    """Use wire numbers 1 through n, including in the text files."""
    for t, row in enumerate(rows, 1):
        used = set()
        for a, b in row:
            need(1 <= a < b <= n and not used.intersection((a, b)),
                 f"illegal matching at time {t}")
            used.update((a, b))
    return rows


def read(file, n):
    rows = [[tuple(map(int, token.split(","))) for token in line.split()]
            for line in file.read_text(encoding="ascii").splitlines()]
    return checked(n, rows)


def reverse(m, rows):
    return [sorted((m+1-b, m+1-a) for a, b in row) for row in rows]


def example(m):
    if m == 1:
        return []
    if m == 2:
        return [[(1, 2)]]
    if m == 6:
        return read(HERE / "six.txt", 6)
    p = read(NETWORKS / f"{m}.txt", m)
    return reverse(m, p) if m in (3, 9) else p


def deadlines(m, rows):
    last = [0]*(m+1)
    for t, row in enumerate(rows, 1):
        for i, j in row:
            last[i] = last[j] = t
    # ceil(log2(i)) for positive i is (i-1).bit_length().
    cost = max(last[i]+(i-1).bit_length() for i in range(1, m+1))
    return last, cost


def compose(m, rows):
    _, cost = deadlines(m, rows)
    out = [[(2*i-1, 2*i) for i in range(1, m+1)]]
    out.extend([] for _ in range(cost))
    for t, (lower, upper) in enumerate(zip(rows, reverse(m, rows)), 1):
        out[t].extend((2*i-1, 2*j-1) for i, j in lower)
        out[t].extend((2*i, 2*j) for i, j in upper)
    h = 1
    while h < m:
        t = cost - (h.bit_length()-1)
        out[t].extend((2*j, 2*(j+h)-1) for j in range(1, m-h+1))
        h *= 2
    return checked(2*m, [sorted(row) for row in out])


def cube(n):
    """Bit x in column i is the value of input wire i on word x."""
    result = [0]
    for i in range(n):
        run = 1 << i
        word = ((1 << run)-1) << run
        width = 2*run
        while width < (1 << n):
            word |= word << width
            width *= 2
        result.append(word)
    return result


def update(bits, row):
    for a, b in row:
        bits[a], bits[b] = bits[a] & bits[b], bits[a] | bits[b]


def ordered(values):
    """Build reference order statistics by serial insertion."""
    out = [0] + list(values)
    for j in range(2, len(out)):
        for i in range(j-1, 0, -1):
            update(out, [(i, i+1)])
    return out


def sorted_wires(bits):
    # Each AND/OR pair preserves the number of ones on every input.
    need(all(not (a & ~b) for a, b in zip(bits[1:], bits[2:])),
         "output inversion")


def verify(m):
    p = example(m)
    last, cost = deadlines(m, p)
    need(cost == J[m], "missed deadline")
    bits = cube(m)
    for row in p:
        update(bits, row)
    sorted_wires(bits)

    net = compose(m, p)
    bits = cube(2*m)
    goals = ordered(bits[i] & bits[i+1] for i in range(1, 2*m, 2))
    for t, row in enumerate(net, 1):
        update(bits, row)
        for i in range(1, m+1):
            if t == last[i]+1:
                need(bits[2*i-1] == goals[i], "missing order statistic")
    sorted_wires(bits)
    print("paired", m, cost, len(net), sum(map(len, net)), 1 << (2*m),
          *last[1:])
    return net


def exceptional():
    net = compose(9, example(9))
    need(net == read(NETWORKS / "pairwise18.txt", 18), "wrong 18-wire example")
    sub = [[(i, j) for i, j in row if j != 18] for row in net]
    need(sub == read(HERE / "seventeen.txt", 17), "wrong projection")
    for n, rows in [(17, sub), (18, net)]:
        bits = cube(n)
        values = [bits[i] & bits[i+1] for i in range(1, 17, 2)]
        values.append(bits[17] if n == 17 else bits[17] & bits[18])
        median = ordered(values)[5]
        for t, row in enumerate(rows, 1):
            update(bits, row)
            if t == 8:
                need(bits[9] == median, "median on wire 9 at time 8")
        sorted_wires(bits)
        print("summary", n, 8, 9, len(rows), sum(map(len, rows)), 1 << n)


def selectors():
    for path in [HERE / "selector.txt", NETWORKS / "three-first.txt"]:
        net = read(path, 9)
        need(len(net) == 7, "selector depth")
        if path.name == "three-first.txt":
            need(len(net[0]) == 3, "selector first matching")
        for x in range(512):
            wires = [0]+[(x >> i) & 1 for i in range(9)]
            for row in net:
                for a, b in row:
                    if wires[a] > wires[b]:
                        wires[a], wires[b] = wires[b], wires[a]
            need(wires[5] == int(x.bit_count() >= 5), "wrong median")
        print("selector", path.name, len(net), sum(map(len, net)), 512)


def main():
    selectors()
    for m in range(1, 11):
        verify(m)
    exceptional()


if __name__ == "__main__":
    main()
