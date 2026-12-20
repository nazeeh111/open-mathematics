"""Generate positive certificates by assembling local paths and cycles."""
from hashlib import sha256
import json
from pathlib import Path
import sys


def make_ring(n):
    def port(v, slot):
        if slot >= 2:
            v = (v - (slot - 1)) % n
        return 8*n + 2*v + slot % 2
    layers = [[], []]
    for v in range(n):
        for s in (0, 2):
            a = 8*v + s
            b = 8*v + 4 + 2-s
            layers[0].append([a, port(v,s), a+4, a+1, port(v,s+1), a+5])
            layers[1].append([a, b, a+1, b+1])
    return dict(order=10*n, layers=layers)


# Numerals and A,B,C denote private vertices. Lower case letters
# a,b,c are contacts. Paths are indexed by the contact they avoid.
WORDS = {
    8: {
        1: "b52c c614a a071b 0536 2437",
        7: "c25b a0536c b14a 0617 2437",
    },
    13: {
        1: "b410CBA98c cB12C963a a0A7b 2345 5678",
        2: "b41Bc c8523a a0CBA987b 012C967A 3456",
        4: "b7A01Bc c8769C23a a0CBA9854b 125634",
        7: "cB14587b a0CBA7698c b43a 012C9A 2365",
    }
}


def templates(size, mask, labels, start):
    permutation = [0, 1, 2]
    if size == 8 and mask != 7:
        j = mask.bit_length() - 1
        permutation[0], permutation[j] = j, 0
        mask = 1

    def decode(c):
        if c in "abc":
            return labels[permutation["abc".index(c)]]
        n = int(c, 16)
        if size == 8 and n%4 != 3:
            n = (n//4)*4 + permutation[n%4]
        return start + n

    words = [list(map(decode, w)) for w in WORDS[size][mask].split()]
    return [words[j] for j in permutation], words[3:]


def make_petersen():
    edges = [(i,(i+1)%5) for i in range(5)] + [
        (5+i,5+(i+2)%5) for i in range(5)] + [(i,5+i) for i in range(5)]
    ports = [[85+j for j,e in enumerate(edges) if v in e] for v in range(10)]
    face = [[5,7,9,6,8]] + [
        [i,(i+1)%5,(i+2)%5,5+(i+2)%5,5+i] for i in range(5)]

    def link(v,w):
        x, = set(ports[v]) & set(ports[w])
        return x

    turns = [[None]*3 for _ in ports]
    orders = []
    for i,walk in enumerate(face):
        order = []
        for j,v in enumerate(walk):
            a = link(v, walk[j-1])
            b = link(v, walk[(j+1)%len(walk)])
            k, = [k for k,t in enumerate(ports[v]) if t not in (a,b)]
            assert turns[v][k] is None
            turns[v][k] = i
            order.append((v,k,a))
        orders.append(order)

    labels = [1]*10
    def parity(i):
        return sum(labels[v] >> k & 1 for v,k,_ in orders[i])%2

    # Root a tree of cover indices at 0. Use one vertex for each
    # parent-child intersection and change the two bits there.
    todo = {0: None}
    while len(todo) < len(face):
        count = len(todo)
        for v,row in enumerate(turns):
            if any(i in todo for i in row):
                j = next(i for i in row if i in todo)
                for i in row:
                    if i not in todo:
                        todo[i] = v, row.index(i), row.index(j)
        assert len(todo) > count
    for i in reversed(todo):
        if i and parity(i):
            v,j,k = todo[i]
            labels[v] ^= (1 << j) | (1 << k)
    assert not any(map(parity,range(len(face))))

    cycles, paths = [], []
    for v in range(10):
        rows, closed = templates(13 if v==0 else 8, labels[v], ports[v], 0 if v==0 else 5+8*v)
        cycles.extend(closed)
        paths.append(rows)
    for order in orders:
        lifted = []
        for v,k,a in order:
            w = paths[v][k]
            if w[0] != a:
                w = w[::-1]
            assert w[0] == a
            lifted.extend(w[:-1])
        cycles.append(lifted)
    return dict(order=100, cycles=cycles, cover=face, turns=labels)


def main(dest):
    assert __debug__
    dest.mkdir(parents=True, exist_ok=True)
    digest = sha256(Path(__file__).read_bytes()).hexdigest()
    for name, fn in (("ring8",lambda:make_ring(8)), ("petersen",make_petersen)):
        path = dest / (name + ".json")
        if path.is_file():
            old = json.loads(path.read_text())
            assert old["producer"] == digest and old["example"] == name, "use a fresh directory"
            print("Reused",name)
            continue
        cert = dict(producer=digest, example=name, **fn())
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(cert,sort_keys=True,separators=(",",":")) + "\n")
        tmp.replace(path)
        print("Constructed",name)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
