"""Exact rescalings of the long-horizon tables and count by capacity.

Run from any directory. The table parameters are included. Use --library DIR to compare it with the Lean library in
a particular checkout, with DIR containing the Prophet58 directory.
"""
from pathlib import Path
from re import fullmatch, findall, MULTILINE
from sys import argv

S = 10**6
P = 10**14
C = 125000
BASE = Path(__file__).resolve().parent


def need(ok, message):
    if not ok:
        raise ValueError(message)


def records(path, columns):
    rows = []
    for line in path.read_text(encoding="ascii").splitlines():
        cells = line.split()
        need(len(cells) == columns and all(x.isdecimal() for x in cells), path.name)
        rows.append(tuple(map(int, cells)))
    return rows


def match(root, row):
    i, *data = row
    name = f"ChannelData{i:02d}.lean"
    text = (root / "Prophet58" / name).read_text(encoding="utf-8")
    block = text.split("def m : Meta :=\n")[1].split("\ndef initial : Stage")[0].strip()
    start, end = block.split("[", 1)[0], block.split("],")[-1]
    need(fullmatch(r"⟨⟨\d+,\d+,\d+,\d+⟩,\d+,\d+,\d+,\s*", start), name)
    need(fullmatch(r"\s*(\d+,){7}\d+⟩", end), name)
    head = list(map(int, start.strip().strip("⟨,").replace("⟩", "").split(",")))
    tail = list(map(int, end.strip()[:-1].split(",")))
    need(head + tail[:2] == data, name + " parameters")
    steps = findall(r"^theorem step([0-9]+) :", text, MULTILINE)
    need(steps and list(map(int, steps)) == list(range(len(steps))),
         name + " transition numbering")


def prices(l, B, j):
    a = b = 1
    for h in range(j + 1):
        a *= (l+h)*B
        b *= l*(B-h)
    return a, b


def check(table, row):
    i, ll, uu, R, J, cap, j, mu, A, L = table
    number, l, u, B, c, shift, eps, w, rho, d, e, s, inv, loss, rate, bill = row
    need(number == i and 5 <= ll <= l <= u <= uu <= 4449, "selection interval")
    need(2000 <= B <= 56000 and 1 <= j < B and mu > 0, "budgets")
    need(1 <= R and 1 <= J and uu <= cap**2 and u <= c**2, "geometry")
    need(1 <= eps < S and eps*27**w >= S*10**w, "logarithm")
    need(1 <= rho and rho+(1+w)*eps <= S, "space scale")
    need(2*R*shift*rho >= (2*J+1)*c*S, "left endpoint")
    need((shift+1)*S <= B*(eps+8*(1+2*cap)), "time scale")
    need(c*S <= B*d and d <= S and inv*inv*u <= S*S, "reciprocals")
    need(s*s*(B+u) <= S*S*B and e*e*u*(B+u) <= S*S*B, "square roots")
    num = 15265*S*S + 11750*e*S - 1500*e*e - 10000*d*e - 10300*d*d
    need(100000*S*S*loss <= s*num and S*S <= rate*S+loss*inv, "loss")
    top, bottom = prices(l, B, j)
    need(mu*S**(j+1)*top <= P*bill*(S-eps)**j*bottom, "moment")
    surplus = rho*loss*B - S*A*B - S*L - rate*bill*B
    need(surplus >= 100*rho*B, "net comparison")
    return 10**12*surplus//(S*rho*B)


def main(root=None, home=BASE):
    tables = records(home / "tables.txt", 10)
    bands = records(home / "bands.txt", 16)
    need(len(tables) == 26 and len(bands) == 79, "file lengths")
    need([r[0] for r in tables] == list(range(26)), "table IDs")
    if root is not None:
        for row in tables:
            match(root, row)
        print("Matched all 26 sets of parameters with the long-horizon Lean tables")
    minimum = []
    previous = 4
    counts = []
    removed = 0
    active = set()
    for n, row in enumerate(bands, 1):
        i, l, u, B = row[:4]
        need(i < 26 and l == previous+1, "gap or overlap")
        active.add(i)
        previous = u
        floor = check(tables[i], row)
        minimum.append((floor, n))
        for k in range(l, u+1):
            limit = C if k <= 2500 else min(C, 1+(2500*k-1)//(k-2500))
            need(B <= limit and k < 8*B, "empty interval or capacity")
            removed += limit-B
            counts.append((k, B))
    need(previous == 2616 and active == set(range(26)), "coverage")
    need(max(k+B for k, B in counts) == 58616, "upper endpoint")
    need(117*58616 >= 2617**2, "far corner")
    need(2616*55999 < 2500*(2616+55999), "attainment")
    need(removed == 228572088, "count of eliminated pairs")
    # Test the local displacement at the precise left edge as in the paper.
    chosen = bands[66]
    R, J, oldcap = tables[chosen[0]][3:6]
    k, M, eps, rho = chosen[2], chosen[3], chosen[6], chosen[8]
    need((k, M, eps, rho, R, J, oldcap) == (1179, 35000, 784, 992944, 46, 61, 38),
         "support example")
    need((2*J+1)**2*k*S*S < (2*R*66*rho)**2 and (66*rho)**2 < 4*k*S*S,
         "left constant part")
    need(67*(S-eps) > (1290+8*(1+2*oldcap))*M and 3**6*1290 < S and
         S-7*1290 < rho, "old jump constraint")
    print("Checked the constant part and failed jump constraint at row 67")
    print("79 bands covering capacities 5 through 2616")
    print("Smallest guaranteed normalized surplus in trillionths and row", *min(minimum))
    print("Pairs removed", removed)
    print("Pairs remaining from 373891935", 373891935-removed)
    print("Largest rejection budget and longer horizon", 55999, 58615)


if __name__ == "__main__":
    if len(argv) == 3 and argv[1] == "--library":
        main(Path(argv[2]))
    elif len(argv) == 1:
        folder = BASE / "lean"
        main(folder if folder.is_dir() else None)
    else:
        raise SystemExit("usage: python3 -I -B check.py [--library DIR]")
