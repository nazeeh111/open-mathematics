"""Check finite records from the defining equations. No construction imports."""
from copy import deepcopy
from itertools import combinations
from json import loads
from pathlib import Path


def demand(ok, field):
    if not ok:
        raise ValueError(f"invalid certificate at {field}")


def field(a, b):
    # Powers of the residue of X modulo X^3+X+1, in order.
    g = (1, 2, 4, 3, 6, 7, 5)
    return g[(g.index(a)+g.index(b)) % 7] if a and b else 0


def dot(a, b):
    return bin(a & b).count("1") % 2


def erasures(rec):
    demand(rec["grid"] == dict(bits=3, dimension=2, message_bits=12, side=2), "grid")
    demand(rec["field_polynomial"] == 11 and rec["length"] == 4096, "GF(8)")
    inn = rec["inner"]
    demand(len(inn) == 64 and set(inn) <= set(range(8)), "inner letters")
    demand(min(sum(dot(x, a) for a in inn) for x in range(1, 8)) > 8, "inner distance")
    deleted = set(rec["erased"])
    demand(len(deleted) == 32 and deleted <= set(range(4096)), "erasure set")
    demand(len(rec["repairs"]) == 12 and len(rec["columns"]) == 12, "repairs")
    for i, repair in enumerate(rec["repairs"]):
        demand(len(repair) == len(set(repair)) <= 512, "repair cost")
        demand(set(repair) <= set(range(4096)) - deleted, "read erased bit")
        demand(rec["columns"][i] == 1 << i, "claimed unit vector")
        # On a 2 by 2 grid the interpolant is bilinear. Recompute each
        # queried bit on every message basis vector without building E.
        for v in range(12):
            u, w = divmod(v//3, 2)
            total = 0
            for place in repair:
                x, y = divmod(place//64, 8)
                value = field(1 << (v % 3), field(x ^ (1-u), y ^ (1-w)))
                total ^= dot(value, inn[place % 64])
            demand(total == int(i == v), "interpolation")


def complete_clause(c, x):
    return any(((x >> (abs(v)-1)) & 1) == (v > 0) for v in c)


def local(rec):
    scheme, cert = rec["instance"], rec["certificate"]
    demand(scheme["variables"] == 3 and scheme["alphabet"] == 4, "local size")
    cs = scheme["clauses"]
    demand(len(cs) == 8 and all(len(c) == 3 for c in cs), "3-CNF")
    table = scheme["table"]
    demand(len(table) == 8 and all(len(w) == 2 for w in table), "table")
    # Obtain maximum list size from the dual problem of choosing messages.
    best = 0
    for flag in range(256):
        imgs = [table[i] for i in range(8) if flag >> i & 1]
        if sum(len(set(values)) for values in zip(*imgs)) <= 4:
            best = max(best, len(imgs))
    demand(best == rec["max_respected_at_cost_4"], "adversarial lists")
    test = cert["test"]
    demand(len(test["blocks"]) <= 3 and len(test["clauses"]) <= 3, "test size")
    members = []
    for b, masks in test["blocks"]:
        for j, mask in enumerate(masks):
            for a in range(4):
                if not (mask >> a & 1):
                    members.append(8*b + 4*j + a)
    demand(sorted(members) == rec["missed_members"], "incidence")
    demand(not set(members).intersection(rec["rows"]), "not missed")
    keep = set(range(7)) - set(cert["erased"])
    demand(all(set(s) <= keep for s in cert["repairs"]), "live bits")
    valid_after_deletion = []
    for x in range(8):
        y = [dot(a, x) for a in scheme["generator"]]
        demand(all(sum(y[i] for i in supp) % 2 == (x >> v & 1)
                   for v, supp in enumerate(cert["repairs"])), "local repair")
        labels = [complete_clause(c, x) for c in cs]
        demand(not all(labels), "unsatisfiable formula")
        if all(labels[:2] + labels[3:]):
            valid_after_deletion.append(x)
        possible = True
        for b, mask in test["blocks"]:
            v = sum(y[i] << j for j, i in enumerate(scheme["blocks"][b]))
            possible &= all(mask[j] >> a & 1 for j, a in enumerate(table[v]))
        demand(not possible or not all(labels[c] for c in test["clauses"]), "shared extension")
    demand(valid_after_deletion == [rec["decoded_after_deleting_clause_2"]], "satisfying assignment")
    for y in range(1 << len(cert["centers"])):
        x = sum(dot(v, y) << i for i, v in enumerate(cert["forms"]))
        demand(not all(complete_clause(cs[c], x) for c in test["clauses"]), "basis")
    return best


def event(x, r, a, e, b):
    winners = {}
    edges = list(combinations(range(r), 2))
    for i, pair in enumerate(edges):
        winners[pair] = pair[x >> (r*b+i) & 1]
    return (all((x >> (i*b)) % (1 << b) == e for i in a)
            and all(win in a for pair, win in winners.items() if a.intersection(pair)))


def cover(rec):
    r = rec["cover"]["rows"]
    members = [set(e) for e in rec["cover"]["members"]]
    if r == 2:
        # Independently list the tests of size at most one from the unit clauses.
        # Each chosen block is the identity on one bit. No-block tests are possible.
        cs = rec["clauses"]
        expected = []
        for mask in (set(), {0}, {1}, {0, 1}):
            for selected in [()] + [(c,) for c in cs]:
                if not any(all(complete_clause(c, x) for c in selected) for x in mask):
                    expected.append({0, 1} - mask)
        demand(expected == members, "local universe")
        optimal = rec["optimum"]
        demand(all(a.intersection(optimal) for a in members), "cover")
        demand(all(any(not a.intersection(s) for a in members)
                   for s in combinations(range(r), len(optimal)-1)), "lower bound")
        demand(all(a.intersection(rec["charged_rows"]) for a in members), "charged cover")
        demand([x for x in (0, 1) if all(complete_clause(c, x) for c in cs)]
               == ([] if rec["decoded_assignment"] is None else [rec["decoded_assignment"]]),
               "answer")
        b = (32*len(members)-1).bit_length()
    else:
        demand(r == 3 and len(members) == 3, "triangle")
        b = 2
    dim = b*r + r*(r-1)//2
    # All fixture rows lie in one cluster. A single survivor produces
    # 2^b pointer leaves, plus the lengths of its incident conjunctions.
    costs = [(1 << b) + sum(len(a)*(b+r-len(a)) for a in members if v in a)
             for v in range(r)]
    chosen = rec["optimum"] if r == 2 else [0, 1]
    raw_size = sum(costs[v] for v in chosen)
    values = [0] * (1 << dim)
    for e, a in enumerate(members):
        for x in range(1 << dim):
            success = event(x, r, a, e, b)
            if r == 2:
                pins, value = rec["terms"][e]
                demand((x & pins == value) == success, "literal sign")
            if success:
                demand(values[x] == 0, "shared cluster")
                values[x] = 1+e
    positives = sum(v > 0 for v in values)
    bound = rec["threshold"]
    demand(0 <= bound <= len(values), "threshold range")
    demand(sum(i < bound or v > 0 for i, v in enumerate(values)) * 2 == len(values),
           "balanced interval")
    if r == 2:
        demand(rec["dimension"] == dim and positives == rec["raw_positives"]
               and 2*rec["balanced_positives"] == len(values), "mass")
        demand(max(m.bit_count() for m, _ in rec["terms"]) == rec["width"], "width")
        true_leaves = bound.bit_count()
        demand(rec["leaves"] == [raw_size, true_leaves + (dim+1-true_leaves)*raw_size],
               "prefix tree counts")
    else:
        demand(raw_size == rec["leaves"], "triangle tree counts")
        demand(len({(i, v) for i, v, _ in rec["pins"]}) == 2*dim, "pin count")
        for i, v, e in rec["pins"]:
            count = sum(x >> i & 1 == v and hit == 1+e for x, hit in enumerate(values))
            demand(count * 2**rec["width"] >= 2**(dim-1), "pin mass")
    return len(values)


def verify(records):
    erasures(records["erasure"])
    maximum = local(records["local"])
    points = sum(cover(records[k]) for k in ("yes", "no", "triangle"))
    return points, maximum


if __name__ == "__main__":
    data = loads(Path(__file__).with_name("certificates.json").read_text())
    count, maximum = verify(data)
    print(f"Independent replay passed at {count:,} Boolean inputs. Maximum list size {maximum}.")
    # Nearby mutations should be rejected by the actual verification conditions.
    for kind, edit in (("repair", lambda d: d["erasure"]["repairs"][0].clear()),
                        ("clause", lambda d: d["local"]["certificate"]["test"]["clauses"].pop()),
                        ("threshold", lambda d: d["yes"].__setitem__("threshold", 0)),
                        ("event", lambda d: d["no"]["terms"][0].__setitem__(1, 1))):
        broken = deepcopy(data)
        edit(broken)
        try:
            verify(broken)
        except ValueError as e:
            print(kind, "mutation rejected by", e)
        else:
            raise SystemExit(f"unrejected {kind} mutation")
