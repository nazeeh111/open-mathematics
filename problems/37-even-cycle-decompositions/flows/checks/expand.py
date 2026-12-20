"""Expand the six printed cycles into the two example partitions."""
import json
from pathlib import Path
import sys

BASE = ["01234", "01685", "04975", "12796", "23857", "34968"]
ODD = "0000211255"
ROUTES = {7: ("a04b", "a315c", "b326c", "052416"),
          8: ("a05b", "a436c", "b172c", "06142537")}


def generate(n):
    starts = [0] + [7 * k + n - 85 for k in range(1, 11)]

    def turn(v, face):
        i = face.index(str(v))
        return int(face[i-1]), int(face[(i+1) % 5])

    labels = []
    for v in range(10):
        a,b = sorted(turn(v, BASE[int(ODD[v])]))
        c, = {u for face in BASE if str(v) in face for u in turn(v, face)} - {a,b}
        labels.append([a,b,c])

    links = [(v,u) for v in range(10) for u in sorted(labels[v]) if v < u]

    def contact(v,u):
        return starts[10] + links.index((min(v,u),max(v,u)))

    cycles = []
    arcs = {}
    for v in range(10):
        words = ROUTES[starts[v+1] - starts[v]]

        def expand(word):
            return [starts[v] + int(z) if z.isdigit() else
                    contact(v,labels[v]["abc".index(z)]) for z in word]
        cycles.append(expand(words[-1]))
        for word in words[:-1]:
            x = labels[v]["abc".index(word[0])]
            y = labels[v]["abc".index(word[-1])]
            arcs[x,v,y] = expand(word)
            arcs[y,v,x] = arcs[x,v,y][::-1]

    for face in BASE:
        lifted = []
        for digit in face:
            x,y = turn(int(digit),face)
            lifted += arcs[x,int(digit),y][:-1]
        cycles.append(lifted)
    edges = sorted(sorted((x,y)) for c in cycles for x,y in zip(c,c[1:]+c[:1]))
    return {"order":n,"edges":edges,"cycles":cycles}


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(exist_ok=True,parents=True)
    for n in (85,86):
        path = out / f"petersen-{n}.json"
        data = (json.dumps(generate(n),sort_keys=True,separators=(",",":"))+"\n").encode()
        if path.exists():
            if path.read_bytes() != data:
                raise ValueError(f"changed witness {path}, use a fresh directory")
            print("Unchanged",n)
        else:
            tmp = path.with_suffix(".partial")
            tmp.write_bytes(data)
            tmp.replace(path)
            print("Created",n)
