"""Check the opening reductions and the small truth table in the proof."""
from itertools import combinations, permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent
SITES = tuple(range(9))
FIRST = ("102345678", "103245678")
SPARSE = ("210436587", "230165487")
TWO = ("021436587", "034126587", "045612387", "230146587",
       "240513687", "321046587", "345012687", "456701238")
LOW = ("de", "ce", "be", "bd", "ae")
HIGH = ("def", "bde", "bce", "ade", "ace", "abe")
LETTERS = "abcdef"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def encode(row):
    indices = list(SITES)
    used = set()
    for i, j in row:
        require(i in SITES and j in SITES and i != j, "bad pair")
        require(not used.intersection((i, j)), "shared port")
        used.update((i, j))
        indices[i], indices[j] = j, i
    return "".join(map(str, indices))


def decode(code):
    require(len(code) == 9, "bad length")
    row = tuple((i, int(j)) for i, j in enumerate(code) if i < int(j))
    require(encode(row) == code, "bad matching")
    return row


def rows(ports):
    if not ports:
        yield ()
        return
    i, *rest = ports
    yield from rows(rest)
    for pos, j in enumerate(rest):
        for tail in rows(rest[:pos]+rest[pos+1:]):
            yield ((i, j),) + tail


def through(x, row):
    for i, j in row:
        if (x >> i) & 1 and not (x >> j) & 1:
            x ^= (1 << i) | (1 << j)
    return x


def levels(code, side):
    schedule = [decode(code[t:t+9]) for t in range(0, len(code), 9)]
    out = set()
    for x in range(512):
        if x.bit_count() != 4+side:
            continue
        for row in schedule:
            x = through(x, row)
        out.add(x)
    return out


def orbit(row, pairs):
    """Apply pair permutations, raw permutations and global duality."""
    raw = tuple(range(2*pairs, 9))
    for blocks in permutations(range(pairs)):
        for tail in permutations(raw):
            for flip in (0, 1):
                p = tuple(2*j+(side ^ flip) for j in blocks for side in (0, 1)) + tail
                yield encode((p[i], p[j]) for i, j in row)


def complete(first, second):
    """Return the saturated row and the oriented additions."""
    old = set(first)
    remain = [edge for edge in second if edge not in old]
    raw = set(SITES) - {v for p in first for v in p}
    free = set(SITES) - {v for p in remain for v in p}
    lower = {i for i, _ in first}
    upper = {j for _, j in first}
    avoid = old | {(j, i) for i, j in old}
    added = []
    # Use a low end first if neither port of a single pair was used.
    while len(free) > 1:
        choices = sorted((i, j) for i in free & (lower | raw)
                         for j in free & (upper | raw)
                         if i != j and (i, j) not in avoid)
        require(choices, "uncovered saturation case")
        i, j = choices[0]
        added.append((i, j))
        free.difference_update((i, j))
    return encode(remain+added), tuple(added)


def classify():
    all_rows = list(rows(SITES))
    require(len(set(map(encode, all_rows))) == len(all_rows) == 2620, "row count")
    for first_code, representatives in zip(FIRST, (SPARSE, TWO)):
        first = decode(first_code)
        original = levels(first_code, 0) | levels(first_code, 1)
        classes = {}
        for representative in representatives:
            for r in orbit(decode(representative), len(first)):
                require(classes.setdefault(r, representative) == representative,
                        "repeated orbit")
        counts = dict.fromkeys(representatives, 0)
        verified = set()
        for second in all_rows:
            r, added = complete(first, second)
            require(r in classes, "unknown representative")
            counts[classes[r]] += 1
            # Check the local reason for inclusion on both middle levels.
            # A repeat of a first comparison fixes every such word. Each
            # added gate acts on unused ports, so can run before row two.
            for edge in added + tuple(p for p in second if p in first):
                if edge in verified:
                    continue
                for x in original:
                    q = through(x, [edge])
                    require(q in original, "not closed under an addition")
                    if edge in first:
                        require(q == x, "a repeat can change a word")
                verified.add(edge)
        require(all(counts.values()) and sum(counts.values()) == 2620, "coverage")
        print("coverage", first_code, len(classes), *counts.values())
    # Complement and permute all columns to exchange the two levels.
    code = FIRST[0]+SPARSE[1]
    p = (3, 2, 1, 0, 6, 5, 4, 8, 7)
    other = {sum((1-(x >> j & 1)) << i for i, j in enumerate(p))
             for x in levels(code, 0)}
    require(other == levels(code, 1), "missing dual polarity")


def evaluate(formula, values):
    """Read a binary AND/OR expression in prefix order, with one-based leaves."""
    tokens = iter(formula)

    def expr():
        c = next(tokens)
        if c in "&|":
            a, i = expr()
            b, j = expr()
            return (a & b if c == "&" else a | b), 1+max(i, j)
        require(c in "123456789", "unknown input")
        return values[int(c)-1], 0

    result = expr()
    require(next(tokens, None) is None, "trailing expression")
    return result


def check_witness(code, formula, height):
    schedule = [decode(code[t:t+9]) for t in range(0, len(code), 9)]
    for x in range(512):
        y = x
        for row in schedule:
            y = through(y, row)
        z, h = evaluate(formula, [(y >> i) & 1 for i in SITES])
        require(h == height and z == (x.bit_count() >= 5), "wrong expression")
    print("formula", len(schedule), height, formula, 512)


def kernel():
    # Generate syntax trees without identifying equal truth tables.
    # Arguments are unordered. An equal pair of subtrees reduces to one.
    inputs = LOW+HIGH
    pool = [(sum((letter in w) << i for i, w in enumerate(inputs)), str(j))
            for j, letter in enumerate(LETTERS, 1)]
    for count in (36, 1296):
        enlarged = list(pool)
        for (x, f), (y, g) in combinations(pool, 2):
            enlarged.append((x & y, "&"+f+g))
            enlarged.append((x | y, "|"+f+g))
        pool = enlarged
        require(len(pool) == count, "wrong syntax count")
    result = ((1 << len(HIGH))-1) << len(LOW)
    require(not any(x == result for x, f in pool), "unexpected short formula")
    expressions = []
    for (x, f), (y, g) in combinations(pool, 2):
        if (x & y) == result:
            expressions.append("&"+f+g)
        if (x | y) == result:
            expressions.append("|"+f+g)
    require(len(expressions) == 1, "nonunique expression")
    s = expressions[0]
    require(len(s) == 15, "not full height")
    # Check the unique formula on all 64 words, even away from the 11 tests.
    for x in range(64):
        values = [(x >> j) & 1 for j in range(6)]
        a, b, c, d, e, f = values
        target = ((a & b) | c | d) & ((b & e) | a | f)
        require(evaluate(s, values) == (target, 3), "wrong expression")
    terms = {frozenset(s[k+1:k+3]) for k in range(len(s)-2)
             if s[k] in "&|" and s[k+1:k+3].isdigit()}
    require(terms == set(map(frozenset, ("12", "34", "25", "16"))),
            "wrong simultaneous reads")
    print("kernel", len(LOW), len(HIGH), 1296, 1296*1295, s)


def locate(code):
    """Locate the two displayed six-variable tables directly on the nine wires."""
    x, y = levels(code, 0), levels(code, 1)
    for dual in (0, 1):
        a, b = (x, y) if not dual else ({511-i for i in y}, {511-i for i in x})
        fixed = {j for j in SITES if len({v >> j & 1 for v in a | b}) == 1}
        require(len(fixed) == 3, "wrong number of fixed sites")
        if len(a) not in (5, 6) or len(b) != 6:
            continue
        for p in permutations(sorted(set(SITES)-fixed)):
            def convert(words):
                return {"".join(s for i, s in zip(p, LETTERS) if w >> i & 1)
                        for w in words}
            if convert(b) != set(HIGH):
                continue
            extra = () if len(a) == 5 else ("bc",)
            if convert(a) == set(LOW+extra):
                return dual, "".join(str(j+1) for j in p), int(bool(extra))
    raise ValueError("missing embedding")


def classify_survivors(lines):
    rows = [s.split()[2] for s in lines if s.startswith("survivor 3 ")]
    require(len(set(rows)) == len(rows) == 19, "incomplete list of four layers")
    extra = 0
    for row in rows:
        dual, names, more = locate(row)
        extra += more
        print("embedding", row, dual, names, more)
    require(extra == 10, "wrong number of extra words")


def basic():
    classify()
    kernel()
    check_witness("103245678034126587452801763260573148", "&|&45|37|&56|14", 3)


if __name__ == "__main__":
    basic()
