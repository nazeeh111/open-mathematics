#!/usr/bin/env python3
"""Exact checker for seven-cycle certificates. Only the Python standard library.

No search or third-party verifier is imported. Every nontrivial union must
pass a recursive rectangle separation test or a direct physical point test.
"""
import gzip
import json
from functools import cache
from itertools import combinations, product
from math import comb, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
ABC = "BNADOHV"
P = 7**5


def check(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    path = Path(path)
    with (gzip.open if path.suffix == ".gz" else open)(path, "rt") as stream:
        return json.load(stream)


def bits(points):
    z = 0
    for x in points:
        check(type(x) is int and 0 <= x < P, "invalid physical symbol")
        z |= 1 << x
    return z


def digits(x):
    return tuple(x // (7**i) % 7 for i in range(5))


def encode(*xs):
    return sum((x % 7) * 7**i for i, x in enumerate(xs))


def turn(x):
    """The emitted five letters of an entry stored in a width 3–9 factor."""
    a, b, c, d, e = digits(x)
    return encode(a, 2-c, e, b, 2-d)


def ten_turn(x):
    a, b, c, d, e = digits(x)
    return encode(2-b, d, a, 2-c, e)


# Parallel dilation on the five cyclic axes. Each step includes the
# original set. The two masks stop carry between adjacent base-7 digits.
AXES = [(s, sum(1 << i for i in range(P) if i // s % 7 == 0))
        for s in (1, 7, 49, 343, 2401)]


def near(m):
    for s, lo in AXES:
        hi = lo << (6*s)
        m |= ((m & ~hi) << s) | ((m & hi) >> (6*s)) | \
             ((m & ~lo) >> s) | ((m & lo) << (6*s))
    return m


@cache
def ball(x):
    return near(1 << x)


@cache
def physical(points):
    m = bits(points)
    check(len(points) == m.bit_count() > 0, "empty or repeated point")
    for p in points:
        check(m & ball(p) == 1 << p, f"conflict in a five-letter factor at {p}")
    return m, near(m)


def factor(xs):
    return tuple(sorted(xs))


def seed():
    s = read(DATA / "bpz_seed.json")
    h, v, aux = map(lambda k: factor(s[k]), ("PH", "PV", "X"))
    o = factor(pair[0] for pair in s["private_pairs"])
    b = factor(set(s["I0"]) - set(o))
    hn, vn = physical(h)[1], physical(v)[1]
    n, a, d = [], [], []
    for x in aux:
        t = 1 << x
        check(not (hn & vn & t), "double contact")
        (d if hn & t else a if vn & t else n).append(x)
    f = (b, tuple(n), tuple(a), tuple(d), o, h, v)
    check(list(map(len, f)) == [359, 322, 19, 26, 8, 8, 8], "seed sizes")
    for x in (*f, aux, factor(s["I0"])):
        physical(x)
    return f


SEED = seed()
EVEN = physical(SEED[1])[1]
ODD = physical(SEED[2])[1] | physical(SEED[3])[1]


def mask(x):
    t = 1 << x
    return int(bool(t & EVEN)) + 2 * bool(t & ODD)


# Bit b in a parity mask means that the closed neighbourhood contains a
# word of parity b. A product has the XOR sumset of the two masks.
def combine(a, b):
    return sum(1 << t for t in {i ^ j for i in range(2) for j in range(2)
                                if a & (1 << i) and b & (1 << j)})


@cache
def convolution(u, v):
    h = [0]*4
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            h[combine(i, j)] += x*y
    return tuple(h)


@cache
def histogram(f):
    h = [0]*4
    for x in f:
        h[mask(turn(x))] += 1
    return tuple(h)


def ten_words():
    """Materialize all length-ten words, then verify from scratch by fibres."""
    g = {c: tuple(map(ten_turn, f)) for c, f in zip(ABC, SEED, strict=True)}
    rules = read(DATA / "rules.json")["S2a"]
    words = {(x, y) for a, b in rules["B"] + rules["O"] for x in g[a] for y in g[b]}
    check(len(words) == 134753, "ten-letter base size")
    deltas = {"+": set(), "-": set()}
    for line in (DATA / "exchanges.txt").read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            sign, x, y = line.split()
            deltas[sign].add((int(x), int(y)))
    drop, add = deltas["-"], deltas["+"]
    check(len(drop) == len(add) == 272 and drop <= words and words.isdisjoint(add),
          "invalid exchanges")
    return (words - drop) | add


def check_ten(words):
    fibres = {}
    for x, y in words:
        check(0 <= x < P and 0 <= y < P, "ten-letter range")
        fibres.setdefault(x, []).append(y)
    table = {}
    for x, ys in fibres.items():
        ys_bits, ys_halo = physical(factor(ys))
        for z, halo in table.items():
            if ball(x) & (1 << z):
                check(not (ys_bits & halo), "confusable ten-letter words")
        table[x] = ys_halo
    q = sum(not (mask(x) & mask(y)) for x, y in words)
    return len(words), q


def separated_rows(rows, apart):
    """Test every unordered pair by simultaneous intersection of row sets."""
    n = len(rows)
    check(n > 0 and len(rows[0]) > 0, "empty book")
    conflict = []
    for col in zip(*rows, strict=True):
        by_letter = {}
        for i, a in enumerate(col):
            by_letter[a] = by_letter.get(a, 0) | (1 << i)
        conflict.append({a: sum(m for b, m in by_letter.items() if not apart(a, b))
                         for a in by_letter})
    for i, row in enumerate(rows):
        hits = (1 << i) - 1
        for c, a in zip(conflict, row, strict=True):
            hits &= c[a]
            if not hits:
                break
        check(not hits, f"unseparated rows {i}, {hits.bit_length()-1}")
    return comb(n, 2)


def physical_rows(factors, rows):
    """Test every physical product pair by indexing the points of each column.

    seen[x] marks every row containing point x in the current column.
    Touching x means containing some y in its closed neighbourhood. A whole
    factor touches the union of these masks. This is exact even for factors
    with partial overlap. Intersect masks across columns for the same row.
    """
    def members(m):
        while m:
            b=m & -m
            yield b.bit_length()-1
            m ^= b

    check(rows and rows[0], "empty side code")
    pending=[(1<<i)-1 for i in range(len(rows))]
    for col in zip(*rows,strict=True):
        by_factor={}
        for i, f in enumerate(col):
            by_factor[f]=by_factor.get(f,0) | (1<<i)
        seen={}
        for f,pos in by_factor.items():
            for x in factors[f]:
                seen[x]=seen.get(x,0) | pos
        active=bits(seen)
        touching={}
        for x in seen:
            state=0
            for y in members(active & ball(x)):
                state |= seen[y]
            touching[x]=state
        hits={}
        for f in by_factor:
            state=0
            for x in factors[f]:
                state |= touching[x]
            hits[f]=state
        for i,f in enumerate(col):
            pending[i] &= hits[f]
        if not any(pending):
            return
    for i,m in enumerate(pending):
        check(not m,f"unseparated side rows {i}, {m.bit_length()-1}")


def book_counts(factors, rows, width):
    # The emitted factors are turn(F). This is an isometry, so geometry
    # can be checked before turning. The histogram must be taken afterwards.
    table = {i: physical(factors[i]) for i in {a for w in rows for a in w}}
    for row in rows:
        check(len(row) == width, "book width")
    physical_rows(factors, rows)
    h = {i: histogram(factors[i]) for i in table}
    total = outside = 0
    for row in rows:
        t = (0, 1, 0, 0)
        for a in row:
            t = convolution(t, h[a])
        total += sum(t)
        outside += t[0] + t[2]
    return total, outside


def side_counts(factors, books, ten):
    for f in factors:
        physical(f)
    sides = {"2": check_ten(ten)}
    for name, rows in books.items():
        check(all(type(i) is int and 0 <= i < len(factors) for w in rows for i in w),
              "invalid factor index")
        sides[name] = book_counts(factors, rows, int(name.split(",")[0]))
    return sides


def ordinary_mask():
    seed_x = bits(SEED[1]+SEED[2]+SEED[3])
    stored = bits(i for i in range(P) if seed_x >> turn(i) & 1)
    check(stored.bit_count()==367, "seed orientation")
    return stored


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def overlap_index(factors, rows):
    """Column, then point, to the set of old products containing that point."""
    tables = []
    for col in zip(*rows,strict=True):
        by_factor = {}
        for i, f in enumerate(col):
            by_factor[f] = by_factor.get(f,0) | 1<<i
        by_point = {}
        for f, mask in by_factor.items():
            for x in factors[f]:
                by_point[x] = by_point.get(x,0) | mask
        tables.append(by_point)
    return tables


def verify_links(factors, books, links):
    """Certify outside(left) perpendicular to inside(right).

    Each right word belongs to the old left code or the ordinary power.
    In the second case a right inside word has even parity. Count the
    union by inclusion-exclusion, after verifying separation of each code.
    """
    if not links:
        return
    stored = ordinary_mask()
    fs = [physical(f)[0] for f in factors]
    for a,b in links:
        check(a in books and b in books and a!=b, "bad comparison names")
        check(a.split(",")[0]==b.split(",")[0], "comparison width")
        tables = overlap_index(factors,books[a])
        for r in books[b]:
            x = [fs[i] for i in r]
            size = prod(t.bit_count() for t in x)
            total = prod((t & stored).bit_count() for t in x)
            if total==size:
                continue
            active = -1
            for t,i in zip(tables,r,strict=True):
                meets = 0
                for z in factors[i]:
                    meets |= t.get(z,0)
                active &= meets
            for j in indices(active):
                block = [t & fs[q] for t,q in zip(x,books[a][j],strict=True)]
                overlap = prod(u.bit_count() for u in block)
                total += overlap - prod((u & stored).bit_count() for u in block)
            check(total==size, f"uncovered alternative row {a} {b}")


def nodes_of(rect):
    """Intern the instructions in first-use order, as in the layout's addresses."""
    unique, ids = {}, []
    for op, *args in rect["nodes"]:
        arity = {"b": 0, "f": 1, "p": 2, "h": 3}[op]
        check(len(args) == arity + 2 * (op == "h"), "bad instruction")
        check(all(type(i) is int and 0 <= i < len(ids) for i in args[:arity]),
              "instruction not earlier")
        key = (op, *(ids[i] for i in args[:arity]), *args[arity:])
        ids.append(unique.setdefault(key, len(unique)))
    return list(unique), ids


def address(width, left, right, direction):
    return ",".join(map(str, (width, left, right, direction)))


def root_floor(m, d=700, places=30):
    t = m * 10**(d * places)
    lo, hi = 0, 7 * 10**places
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**d < t:
            lo = mid
        else:
            hi = mid
    check(lo**d < t < (lo+1)**d, "expected a strict bracket")
    s = str(lo)
    return s[:-places] + "." + s[-places:]


class Grammar:
    """A state is a physical leaf or a disjoint union of aligned products.

    Leaf types are seed points, inside of a side book, and outside of that
    same book. The outside part separates from a pure even family. Opposite pure
    parities of the same length also separate.
    """
    def __init__(self, sides, switches=(), variants=None, links=(), copies=()):
        self.sides = sides
        self.links = set(map(tuple,links))
        self.weights, self.widths, self.rows, self.leaves = [], [], [], {}
        self.neutral = set()
        self.odd = set()
        self.plain = {}
        self.used = set()
        self.apart = cache(self._apart)
        self.intern = {}
        self.gadgets = []
        self.ordinary = []
        self.rules = read(DATA / "rules.json")
        self.layout = read(DATA / "rectangles.json.gz")
        self.nodes, self.raw = nodes_of(self.layout)
        for node in self.nodes:
            self.add_node(*node)
        self.tokens = self.ports()
        base_tokens=tuple(self.tokens)
        groups={}
        for key,paths in [(None,switches),*(variants or {}).items()]:
            check(key is None or (key in sides and ',' in key and paths), "unused alternative")
            for p in paths:
                check(type(p) is list and len(p)%2==1 and all(type(x) is int for x in p)
                      and 0<=p[0]<len(self.tokens),"invalid token address")
                groups.setdefault(p[0],[]).append((p[1:],key))
        for i,paths in sorted(groups.items()):
            self.tokens[i]=self.substitute(self.tokens[i],paths)
        indices = [list(p[:-1])+self.layout["tail_triples"][t]
                   for p in self.layout["parents"] for t in self.layout["templates"][p[-1]]]
        for token,slot,paths,places in copies:
            check(type(token) is int and 0<=token<len(base_tokens), "bad copy source")
            check(type(slot) is int and 0<=slot<10 and places, "bad copy position")
            for addr,tag in paths:
                check(len(addr)%2==0 and all(type(i) is int for i in addr), "copy address")
                check(tag is None or (tag in sides and ',' in tag), "copy label")
            ref=len(self.tokens)
            self.tokens.append(self.substitute(base_tokens[token],paths))
            for i in places:
                check(type(i) is int and 0<=i<len(indices) and indices[i][slot]==token,
                      "copy mismatch or repeated position")
                indices[i][slot]=ref
        self.final = [tuple(self.tokens[i] for i in row) for row in indices]
        check(len(self.final) == 22001, "terminal row count")
        self.root = self.union(self.final, (40, 80, 55, 40, 80, 55, 175, 40, 80, 55))
        check(self.widths[self.root] == 700, "terminal width")
        self.mass = self.weights[self.root]
        self.fillings = {}

    def ordinary_pair(self, k):
        """The even and odd subsets of X^k, with the original five-letter X."""
        if k not in self.plain:
            if k==1:
                even=self.gadgets[0]["N"]
                odd=self.union([(self.gadgets[0][tag],) for tag in "AD"],(5,))
            else:
                a,b=self.ordinary_pair(k-1)
                e,o=self.ordinary_pair(1)
                even=self.union([(a,e),(b,o)],(5*k-5,5))
                odd=self.union([(a,o),(b,e)],(5*k-5,5))
            self.neutral.add(even)
            self.odd.add(odd)
            self.plain[k]=(even,odd)
        return self.plain[k]

    def substitute(self, state, addresses):
        if not addresses:
            return state
        if state in self.leaves:
            kind,name=self.leaves[state]
            check(len(addresses)==1 and not addresses[0][0] and kind in ("inside","outside"),
                  "invalid replacement")
            key=addresses[0][1]
            if key is None:
                return self.ordinary_pair(self.widths[state]//5)[kind=="outside"]
            check(name==key.split(",")[0] and 5*int(name)==self.widths[state],
                  "different widths")
            j,q=self.sides[key]
            check(0<=q<=j, "invalid alternative")
            self.used.add(key)
            return self.leaf(kind,key,self.widths[state],q if kind=="outside" else j-q)
        rows=[list(r) for r in self.rows[state]]
        branches={}
        for path,key in addresses:
            check(len(path)>=2,"address ends above a leaf")
            i,j,*rest=path
            check(0<=i<len(rows) and 0<=j<len(rows[i]),"out-of-range address")
            branches.setdefault((i,j),[]).append((rest,key))
        for (i,j),tails in sorted(branches.items()):
            rows[i][j]=self.substitute(rows[i][j],tails)
        return self.union([tuple(r) for r in rows],tuple(self.widths[u] for u in rows[0]))

    def leaf(self, kind, name, width, weight):
        key = (kind, name)
        if key not in self.intern:
            i = len(self.rows)
            self.intern[key] = i
            self.leaves[i] = key
            self.rows.append(None)
            self.widths.append(width)
            self.weights.append(weight)
        return self.intern[key]

    def _apart(self, i, j):
        if self.widths[i] != self.widths[j]:
            return False
        if i == j:
            return self.weights[i] == 0
        if i > j:
            return self.apart(j, i)
        if (i in self.neutral and j in self.odd) or (j in self.neutral and i in self.odd):
            return True
        if i in self.leaves or j in self.leaves:
            a, x = self.leaves.get(i, (None, None))
            b, y = self.leaves.get(j, (None, None))
            if a == b == "base":
                return not (physical(SEED[x])[1] & physical(SEED[y])[0])
            if a == "outside" and j in self.neutral or b == "outside" and i in self.neutral:
                return True
            if a=="outside" and b=="inside":
                return x==y or (x,y) in self.links
            if a=="inside" and b=="outside":
                return x==y or (y,x) in self.links
            return False
        if self.rows[i] and self.rows[j] and (
                [self.widths[x] for x in self.rows[i][0]] !=
                [self.widths[x] for x in self.rows[j][0]]):
            return False
        return all(any(self.apart(a, b) for a, b in zip(u, v, strict=True))
                   for u in self.rows[i] for v in self.rows[j])

    def union(self, rows, widths):
        rows = tuple(rows)
        key = (widths, rows)
        if key not in self.intern:
            for u in rows:
                check(tuple(self.widths[t] for t in u) == widths, "wrong block lengths")
            if len(rows) > 100:
                separated_rows(rows, self.apart)
            else:
                for u, v in combinations(rows, 2):
                    check(any(self.apart(a, b) for a, b in zip(u, v, strict=True)),
                          f"conflict in union {u} {v}")
            self.intern[key] = len(self.rows)
            self.rows.append(rows)
            self.widths.append(sum(widths))
            self.weights.append(sum(prod(self.weights[a] for a in u) for u in rows))
        return self.intern[key]

    def expand(self, rule, inputs):
        return {c: [tuple(g[a] for g, a in zip(inputs, word, strict=True))
                    for word in self.rules[rule][c]] for c in ABC}

    def add_node(self, op, *args):
        g = self.gadgets
        if op == "b":
            out = {c: self.leaf("base", i, 5, len(f)) for i, (c, f) in enumerate(zip(ABC, SEED))}
            ordinary = True
        elif op == "f":
            out = {c: g[args[0]][d] for c, d in zip(ABC, "BNDAOVH", strict=True)}
            ordinary = self.ordinary[args[0]]
        else:
            l, r = args[:2]
            a, b = g[l], g[r]
            w, z = self.widths[a["N"]], self.widths[b["N"]]
            rows = self.expand("S2a", (a, b))
            ordinary = op == "p" and self.ordinary[l] and self.ordinary[r]
            if ordinary:
                # Needed only for the disjointness of outside with neutral.
                s = self.rules["S2a"]
                check(sorted(s["N"]) == ["AA", "AD", "DA", "DD", "NN"] and
                      sorted(s["A"] + s["D"]) == ["AN", "DN", "NA", "ND"], "parity law")
            if op == "h":
                x = g[args[2]]
                for c in "NAD":
                    rows[c] = [(x[c], b["N"])]
                for k, (mode, dst, last) in enumerate(zip(args[3:], "AD", "DA", strict=True)):
                    if mode == "own":
                        rows["N"].extend((a[c], b[last]) for c in "AD")
                        rows[dst].append((a["N"], b[last]))
                    else:
                        check(mode == "flat" and self.ordinary[l] and w % 5 == 0, "flat operand")
                        name = address(w//5, l, r, k)
                        if name not in self.sides:
                            name = str(w//5)
                        self.used.add(name)
                        j, q = self.sides[name]
                        check(0 <= q <= j, "side counts")
                        rows["N"].append((self.leaf("outside", name, w, q), b[last]))
                        rows[dst].append((self.leaf("inside", name, w, j-q), b[last]))
            out = {c: self.union(rows[c], (w, z)) for c in ABC}
        self.ordinary.append(ordinary)
        if ordinary:
            self.neutral.add(out["N"])
        g.append(out)

    def ports(self):
        reps = []
        for rep in self.layout["representations"]:
            inputs = [self.gadgets[self.raw[j]] for j in rep]
            if len(inputs) == 1:
                reps.append(inputs[0])
            else:
                check(len(inputs) == 3, "arity")
                rows = self.expand("S3b", inputs)
                reps.append({c: self.union(rows[c], (40, 80, 55)) for c in ABC})
        return [reps[i][c] for i, c in self.layout["tokens"]]


def verify(factors, books, ten, m=None, bound=None, switches=(), variants=None, links=(), copies=()):
    sides = side_counts(factors, books, ten)
    verify_links(factors, books, links)
    g = Grammar(sides,switches,variants,links,copies)
    check(set(sides) == g.used, f"unused side book {set(sides)-g.used}")
    if m is not None:
        check(g.mass == int(m), f"wrong mass {g.mass}")
    root = root_floor(g.mass)
    if bound is not None:
        check(root == bound, f"wrong root {root}")
    return dict(**({'switches':switches} if switches else {}),**({'variants':variants} if variants else {}),
                **({'links':links} if links else {}),
                **({'copy_summary':[[t,d,len(p),len(r)] for t,d,p,r in copies]} if copies else {}),
                dimension=700, M=str(g.mass), lower=root,
                factors=len(factors), factor_pairs=sum(comb(len(f), 2) for f in factors),
                side_pairs=sum(comb(len(b), 2) for b in books.values()),
                side_counts=sides, states=len(g.rows), terminal_rows=len(g.final),
                terminal_pairs=comb(len(g.final), 2))


def unpack(doc):
    factors = [factor(f) for f in doc["factors"]]
    return factors, doc["books"], ten_words()


if __name__ == "__main__":
    import sys
    cert = read(sys.argv[1] if len(sys.argv) > 1 else DATA / "code.json.gz")
    result = verify(*unpack(cert), cert["M"], cert["lower"], cert.get("switches",[]), cert.get("variants"),
                    cert.get("links",[]),cert.get("copies",[]))
    if len(sys.argv) == 1:
        check(json.loads(json.dumps(result)) == read(DATA / "verified.json"), "report differs")
        comp = read(DATA / "comparison.json")
        check(int(result["M"]) ** comp["dimension"] > int(comp["M"]) ** result["dimension"],
              "comparison failed")
    print(json.dumps(result, indent=2))
