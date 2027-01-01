"""Exact finite checks for the nested list bound and its weighted form.

Sets are bit masks. Tables and vectors are indexed by masks in increasing
integer order. All randomness is enumerated. Run with Python 3.10 or newer.
"""

from collections import Counter, deque
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, product
from math import lcm, prod
from typing import NamedTuple


def require(condition, message):
    if not condition:
        raise AssertionError(message)


@cache
def subsets(s):
    return tuple(t for t in range(s + 1) if t & s == t)


def bits(s):
    while s:
        i = s & -s
        yield i
        s ^= i


# 1. Find a candidate by pooling, then demand a separate flow certificate.


@cache
def ideals(n):
    """All downward closed families on the n masks, including the empty one."""
    if n == 1:
        return ((), (0,))
    half = ideals(n // 2)
    return tuple(low + tuple(a + n // 2 for a in high)
                 for low in half for high in half if set(high) <= set(low))


def route(mu, q):
    """Augment paths from source through sender A and receiver T to sink."""
    n = len(mu)
    source, sink = 2 * n, 2 * n + 1
    capacity = [[F(0)] * (sink + 1) for _ in range(sink + 1)]
    for a in range(n):
        capacity[source][a] = mu[a]
        capacity[n + a][sink] = q[a]
        for t in subsets(a):
            if q[t] == q[a]:
                capacity[a][n + t] = mu[a]
    while True:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, r in enumerate(capacity[u]):
                if r and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            break
        path = []
        v = sink
        while v != source:
            path.append((parent[v], v))
            v = parent[v]
        step = min(capacity[u][v] for u, v in path)
        for u, v in path:
            capacity[u][v] -= step
            capacity[v][u] += step
    return tuple(tuple(capacity[n + t][a] for t in range(n)) for a in range(n))


def certify(mu, q, flow):
    """Check optimality using the actual transport and the projection inequality."""
    require(len(mu) in (1, 2, 4, 8, 16) and len(flow) == len(q) == len(mu)
            and all(len(row) == len(q) for row in flow),
            "transport dimensions")
    require(tuple(map(sum, flow)) == mu, "sender totals")
    require(tuple(map(sum, zip(*flow))) == q, "receiver totals")
    for a, row in enumerate(flow):
        require(all(q[a] <= q[t] for t in subsets(a)), "decrease")
        for t, x in enumerate(row):
            require(x >= 0 and (not x or (t & a == t and q[t] == q[a])), "support of optimal flow")
    # Indicators of ideals and constant functions generate the decreasing cone.
    residual = tuple(u - v for u, v in zip(mu, q))
    require(sum(r * v for r, v in zip(residual, q)) == 0, "orthogonality")
    for family in ideals(len(mu)):
        require(sum(residual[a] for a in family) <= 0, "projection on an ideal")


def project(mu):
    """Return the decreasing output and one realizing flow for a mass tuple."""
    n = len(mu)
    if n not in (1, 2, 4, 8, 16) or any(
            not isinstance(x, (int, F)) or x < 0 for x in mu):
        raise ValueError("expected nonnegative rational masses on 0 to 4 bits")
    return _project(tuple(mu))


@cache
def _project(mu):
    n = len(mu)
    mu = tuple(map(F, mu))
    scale = lcm(*(x.denominator for x in mu))
    counts = tuple(int(x * scale) for x in mu)
    q = [F(0)] * n
    remaining = set(range(n))
    while remaining:
        # Pool an ideal of largest mean on the remaining masks.
        pools = (tuple(a for a in family if a in remaining) for family in ideals(n))
        level, pool = max((F(sum(counts[a] for a in p), len(p)), p) for p in pools if p)
        for a in pool:
            q[a] = level / scale
        remaining.difference_update(pool)
    q = tuple(q)
    flow = route(mu, q)
    certify(mu, q, flow)
    return q, flow


def check_grid():
    vectors = orders = layers = 0
    for b in range(4):
        n = 1 << b
        k = 3 if b < 3 else 2
        outputs = {m: project(m)[0] for m in product(range(k), repeat=n)}
        for m, q in outputs.items():
            vectors += 1
            scaled = project(tuple(3 * u for u in m))[0]
            require(scaled == tuple(3 * u for u in q), "scaling")
            for other in product(*(range(u, k) for u in m)):
                orders += 1
                require(all(x <= y for x, y in zip(q, outputs[other])), "order")
            for i in bits(n - 1):
                layers += 1
                high = [a for a in range(n) if a & i]
                upper = project(tuple(m[a] for a in high))[0]
                split = project(tuple(3 * m[a] if a & i else 0 for a in range(n)))[0]
                for a, u in zip(high, upper):
                    require(q[a] <= u, "upper layer")
                    require(split[a] == split[a ^ i] == 3 * u / 2, "layer split")
    return vectors, orders, layers


# An expected log is a tuple of (weight, base) pairs. Concatenation adds
# expectations. Compare them by clearing denominators and exponentiating.


def compare(left, right, name, *, equal=False):
    weights = Counter()
    for sign, terms in ((1, left), (-1, right)):
        for w, z in terms:
            if w:
                require(z > 0 and isinstance(z, (F, int)), "invalid logarithm")
                weights[z.numerator] += sign * w
                weights[z.denominator] -= sign * w
    weights.pop(1, None)
    d = lcm(*(w.denominator for w in weights.values()))
    powers = [(z, int(w * d)) for z, w in weights.items() if w]
    if sum(z.bit_length() * abs(e) for z, e in powers) > 16_000_000:
        raise ValueError("denominators too large for this finite checker")
    lhs = prod(z ** e for z, e in powers if e > 0)
    rhs = prod(z ** -e for z, e in powers if e < 0)
    require(lhs == rhs if equal else lhs <= rhs, name)


def weighted(p, terms):
    return tuple((p * w, z) for w, z in terms)


def entropy(law, given=0):
    """Entropy of the tuple key, conditional on its first 'given' entries."""
    require(sum(law.values()) == 1, "probability mass")
    marginal = Counter()
    for key, p in law.items():
        marginal[key[:given]] += p
    return tuple((p, marginal[key[:given]] / p) for key, p in law.items() if p)


# 2. Ordinary retention, the two forms of the potential, and shrinking.


def retain(s, y):
    return F(3 ** y.bit_count(), 4 ** s.bit_count()) if y & s == y else F(0)


def distribution(n, samples):
    """Normalize positive weights on the observed masks, adding repetitions."""
    weights = [F(0)] * n
    for mask, weight in samples:
        require(weight > 0, "positive sample weight")
        weights[mask] += weight
    total = sum(weights)
    return tuple(p / total for p in weights)


def score(mu, q, charge):
    return tuple((p, charge ** y.bit_count() / q[y][s])
                 for y, row in enumerate(mu) for s, p in enumerate(row) if p)


class Profile(NamedTuple):
    mu: tuple
    q: tuple
    flow: tuple
    psi: tuple
    phi: tuple


@cache
def profile(law):
    n = len(law)
    mu = tuple(tuple(p * retain(s, y) for s, p in enumerate(law)) for y in range(n))
    q, flow = zip(*(project(row) for row in mu))
    for y, row in enumerate(q):
        for i in bits((n - 1) ^ y):
            for a, p in enumerate(row):
                other = q[y | i][a]
                require(other <= 3 * p, "observation upper bound")
                if a & i:
                    require(2 * other >= 3 * p, "observation lower bound")
    psi, phi = score(mu, q, 1), score(mu, q, 3)
    joint = {(y, u): p for y, row in enumerate(q) for u, p in enumerate(row) if p}
    compare(psi, entropy(joint), "optimal entropy", equal=True)
    lower = tuple((p, 8 ** s.bit_count()) for s, p in enumerate(law) if p)
    compare(lower, phi, "potential at least three bits per free position",
            equal=sum(p > 0 for p in law) == 1)
    compare(phi, ((1, n ** 3),), "potential upper bound")
    return Profile(mu, q, flow, psi, phi)


@cache
def shrink(n, pairs):
    old = profile(distribution(n, ((s, w) for s, t, w in pairs)))
    new = profile(distribution(n, ((t, w) for s, t, w in pairs)))
    for s, t, w in pairs:
        require(t & s == t, "witness sets must be nested")
        for y in subsets(s):
            z = y & t
            require(old.q[y][s] <= 3 ** (y ^ z).bit_count() * old.q[z][t],
                    "common retention coins")
    cross = score(new.mu, old.q, 3)
    compare(new.phi, cross, "old distribution as a competitor")
    compare(cross, old.phi, "potential after shrinking")


def check_shrinks():
    total = 0
    for b in range(4):
        n = 1 << b
        edges = [(s, t, 1) for s in range(n) for t in subsets(s)]
        for pairs in combinations_with_replacement(edges, 3):
            shrink(n, pairs)
            total += 1
    return total


# 3. Inverse means. X is fair on S. Given X, add each missing bit with
# probability 1/2 to obtain Y. Given Y, retain bits with probability 2/3.


def reverse(y, x):
    return F(2 ** x.bit_count(), 3 ** y.bit_count()) if x & y == x else F(0)


@cache
def channel(s):
    """Possible Y for each X. Check the forward and reverse joint masses."""
    masks = subsets(s)
    rows = tuple(tuple(x | extra for extra in subsets(s ^ x)) for x in masks)
    for x, row in zip(masks, rows):
        p = F(1, len(masks) * len(row))
        for y in masks:
            require((p if y in row else 0) == retain(s, y) * reverse(y, x),
                    "forward and reverse sampling")
    return rows


@cache
def averages(table):
    """Return alpha[j][s] for fair subsets and c[j][y] for reverse sampling."""
    alpha, c = [], []
    for j in (0, 1):
        p = tuple(F(row[j]) for row in table)
        alpha.append(tuple(sum(p[x] for x in subsets(s)) / len(subsets(s))
                           for s in range(len(p))))
        c.append(tuple(sum(reverse(y, x) * p[x] for x in subsets(y))
                       for y in range(len(p))))
    require(all(0 <= a + b <= 1 for a, b in zip(*c)), "reverse table row")
    return tuple(alpha), tuple(c)


@cache
def inverse_means(s, values):
    """Check the induction and its conclusion for g in subset order."""
    masks = subsets(s)
    values = tuple(map(F, values))
    g = dict(zip(masks, values))
    require(len(masks) == len(values) and min(values) > 0, "positive inverse means")
    for y in masks:
        for i in bits(s ^ y):
            require(2 * g[y | i] >= g[y], "ratio after adding a bit")
    means = tuple(sum(g[y] for y in row) / len(row) for row in channel(s))
    inverse = sum(1 / a for a in means) / len(masks)
    if s:
        # Removing the highest bit leaves two contiguous halves of mask order.
        lower = s ^ (1 << (s.bit_length() - 1))
        m = len(masks) // 2
        low, h0 = inverse_means(lower, values[:m])
        high, h1 = inverse_means(lower, values[m:])
        for i, (a, b) in enumerate(zip(low, high)):
            require(2 * b >= a and means[i] == (a + b) / 2 and means[i + m] == b,
                    "conditional means on one bit")
            require((1 / (a + b) + 1 / (2 * b)) ** 4 * a * b ** 3 <= 1,
                    "one-bit inequality to the fourth power")
        require(inverse ** 4 <= h0 * h1 ** 3, "inverse-mean induction step")
    else:
        require(inverse * g[0] == 1, "empty inverse mean")
    logs = tuple((retain(s, y), g[y]) for y in masks)
    compare(((1, inverse),) + logs, (), "inverse-mean inequality")
    return means, inverse


def check_inverses():
    valid = boundary = 0
    for b in range(4):
        n = 1 << b
        for g in product((1, 2, 4), repeat=n):
            differences = [2 * g[y] - g[y ^ i] for y in range(n) for i in bits(y)]
            if all(d >= 0 for d in differences):
                inverse_means(n - 1, g)
                valid += 1
                boundary += 0 in differences
    return valid, boundary


@cache
def row_bound(table, j, s, ratios):
    """For a supported pair, compare 2 log alpha + E log g with log E[c g]."""
    alpha, c = averages(table)
    a = alpha[j][s]
    require(a > 0, "supported symbol has positive average")
    masks = subsets(s)
    means, inverse = inverse_means(s, ratios)
    p = [table[x][j] for x in masks]
    square = sum(v ** 2 * h for v, h in zip(p, means)) / len(masks)
    linear = sum(v * h for v, h in zip(p, means)) / len(masks)
    logs = tuple((retain(s, y), g) for y, g in zip(masks, ratios))
    cg = sum(w * c[j][y] * g for y, (w, g) in zip(masks, logs))
    require(a ** 2 <= square * inverse, "Cauchy-Schwarz")
    require(square <= linear == cg, "p squared and reverse sampling")
    compare(((2, a),) + logs, ((1, cg),), "row inequality")
    return a, logs, cg


# 4. One step at a fixed prefix. Each occurrence carries a symbol, a
# witness set and a positive mass. Normalize before conditioning on J.


@cache
def symbol(table, events):
    n = len(table)
    masses = Counter()
    for j, s, w in events:
        require(w > 0, "event mass")
        masses[j, s] += w
    total = sum(masses.values())
    law = {key: F(w, total) for key, w in masses.items()}
    before = profile(distribution(n, ((s, p) for (j, s), p in law.items())))
    z = Counter()
    for (j, s), p in law.items():
        z[j] += p
    post = {}
    after_psi = after_phi = ()
    for j, p in z.items():
        conditional = distribution(n, ((s, w) for (k, s), w in law.items() if k == j))
        post[j] = profile(conditional)
        after_psi += weighted(p, post[j].psi)
        after_phi += weighted(p, post[j].phi)

    # The ratios include the symbol probability. Entries off support are unused.
    columns = Counter()
    log_g = log_cg = price = ()
    mean_cg = F(0)
    for (j, s), p in law.items():
        ratios = tuple(before.q[y][s] / (z[j] * post[j].q[y][s]) for y in subsets(s))
        a, logs, cg = row_bound(table, j, s, ratios)
        for y, g in zip(subsets(s), ratios):
            columns[j, y] += p * retain(s, y) * g
        log_g += weighted(p, logs)
        log_cg += ((p, cg),)
        price += ((p, 1 / a),)
        mean_cg += p * cg

    # Move each posterior charge along its actual transport. The factor z[j]
    # cancels in columns. Only destinations of positive posterior load count.
    _, c = averages(table)
    charged = transported = F(0)
    for j, posterior in post.items():
        for y, q in enumerate(before.q):
            qj = posterior.q[y]
            moved = sum(sent * q[u] / qj[u] for row in posterior.flow[y]
                        for u, sent in enumerate(row) if sent)
            covered = sum(q[u] for u, p in enumerate(qj) if p)
            require(columns[j, y] <= moved == covered <= sum(q), "transport charge")
            charged += c[j][y] * columns[j, y]
            transported += c[j][y] * moved
    require(charged == mean_cg <= transported <= 1, "unit bound")
    compare(log_g, log_cg + 2 * price, "averaged row inequality")
    compare(log_cg, ((1, mean_cg),), "concavity of log")
    hj = entropy({(j,): p for j, p in z.items()})
    compare(log_g + before.psi, hj + after_psi, "entropy identity", equal=True)
    compare(log_g + before.phi, hj + after_phi, "linear term cancels", equal=True)
    compare(hj + after_phi, before.phi + 2 * price, "one-step bound")


# 5. A list has two symbols j,k, witnesses s,t, and the product of its two
# table averages. Use mass one for counting and the maximizing weight for
# the weighted corollary. Choose the first pair in mask order in case of ties.


class Chain(NamedTuple):
    j: int
    k: int
    s: int
    t: int
    alpha_product: F
    mass: F


def value(n, t, likelihood):
    return F(8 ** t.bit_count(), n ** 3) * likelihood ** 2


@cache
def branch(first, following, j, thresholds):
    n = len(first)
    a = averages(first)[0][j]
    result = []
    for k in (0, 1):
        b = averages(following)[0][k]
        pairs = ((s, t) for s in range(n) for t in subsets(s))
        if thresholds is None:
            s, t = max(pairs, key=lambda pair: value(n, pair[1], a[pair[0]] * b[pair[1]]))
            mass = value(n, t, a[s] * b[t])
            if not mass:
                continue
        else:
            pair = next(((s, t) for s, t in pairs
                         if a[s] >= thresholds[0] and b[t] >= thresholds[1]), None)
            if pair is None:
                continue
            s, t = pair
            mass = F(1)
        result.append(Chain(j, k, s, t, a[s] * b[t], mass))
    if result:
        symbol(following, tuple((r.k, r.t, r.mass) for r in result))
    return tuple(result)


@cache
def telescope(n, chains, maximizing):
    """Check the entropy chain and retain the terminal potential."""
    total = sum(r.mass for r in chains)
    law = {(r.j, r.k): r.mass / total for r in chains}
    start = profile(distribution(n, ((r.s, r.mass) for r in chains)))
    end = price = score_cost = ()
    first = {}
    for j in (0, 1):
        pairs = tuple((r.s, r.t, r.mass) for r in chains if r.j == j)
        if pairs:
            shrink(n, pairs)
            first[(j,)] = sum(w for s, t, w in pairs) / total
    for r in chains:
        p = law[r.j, r.k]
        end += weighted(p, profile(distribution(n, [(r.t, 1)])).phi)
        price += ((p, 1 / r.alpha_product),)
        score_cost += ((p, 1 / value(n, r.t, r.alpha_product)),)
    h = entropy(law)
    compare(h, entropy(first) + entropy(law, 1), "list entropy chain", equal=True)
    compare(h + end, start.phi + 2 * price, "telescoped bound")
    compare(start.phi + 2 * price, end + score_cost, "terminal charge")
    compare(h, score_cost, "terminal potential bound")
    if maximizing:
        compare(h, score_cost + ((1, total),), "normalizing constant", equal=True)
        require(total <= 1, "weighted list bound")
    else:
        compare(h, ((1, len(chains)),), "uniform list entropy", equal=True)


def checked_tables(tables):
    if (len(tables) != 3 or len(tables[0]) not in (1, 2, 4, 8, 16)
            or any(len(t) != len(tables[0]) for t in tables)
            or any(len(row) != 2
                   or any(not isinstance(p, (int, F)) or p < 0 for p in row) or sum(row) > 1
                   for table in tables for row in table)):
        raise ValueError("invalid two-step tables")
    return tuple(tuple(tuple(row) for row in table) for table in tables)


def check_family(tables, thresholds):
    first, zero, one = tables
    chains = branch(first, zero, 0, thresholds) + branch(first, one, 1, thresholds)
    if chains:
        symbol(first, tuple((r.j, r.s, r.mass) for r in chains))
        telescope(len(first), chains, thresholds is None)
    if thresholds is not None:
        require(len(chains) * prod(thresholds) ** 2 <= len(first) ** 3, "list bound")
    return chains


def check_lists(tables, thresholds):
    """Check binary lists of length two. Return (j, k, S1, S2) witnesses."""
    if len(thresholds) != 2 or any(
            not isinstance(p, (int, F)) or not 0 < p <= 1 for p in thresholds):
        raise ValueError("invalid thresholds")
    chains = check_family(checked_tables(tables), tuple(thresholds))
    return tuple(r[:4] for r in chains)


def list_weights(tables):
    """Return the four maximizing weights in order 00, 01, 10, 11."""
    chains = check_family(checked_tables(tables), None)
    scores = [F(0)] * 4
    for r in chains:
        scores[2 * r.j + r.k] = r.mass
    require(sum(scores) <= 1, "sum of maximizing weights")
    return tuple(scores)


def check_tables():
    families = empty = lists = 0
    for b in range(3):
        rows = ((1, 0), (0, 1))
        if b < 2:
            rows += ((0, 0), (F(1, 2), F(1, 2)))
        choices = tuple(product(rows, repeat=1 << b))
        # Every positive attainable row average lies on this grid.
        d = 2 if b == 0 else 4
        grid = tuple(F(i, d) for i in range(1, d + 1))
        for thresholds in product(grid, repeat=2):
            for tables in product(choices, repeat=3):
                chains = check_family(tables, thresholds)
                families += 1
                empty += not chains
                lists += len(chains)
    return families, empty, lists


def check_weighted():
    families = positive = equalities = 0
    for b in range(3):
        tables = tuple(product(((1, 0), (0, 1)), repeat=1 << b))
        for triple in product(tables, repeat=3):
            scores = list_weights(triple)
            families += 1
            positive += sum(w > 0 for w in scores)
            equalities += sum(scores) == 1
    return families, positive, equalities


def deterministic(labels):
    return tuple((1 - j, j) for j in labels)


def check_increasing():
    counts = []
    for b in range(5):
        n = 1 << b
        count = 0
        for f in product((0, 1), repeat=n):
            if all(f[s ^ i] <= f[s] for s in range(n) for i in bits(s)):
                table = deterministic(f)
                dual = deterministic(1 - f[n - 1 - x] for x in range(n))
                check_lists((table, table, dual), (F(1, 2),) * 2)
                count += 1
        counts.append(count)
    require(counts == [2, 3, 6, 20, 168], "increasing functions")
    return sum(counts)


def examples():
    mu = (0, 6, 1, 4)
    q, flow = project(mu)
    require(q == (3, 3, F(5, 2), F(5, 2)), "example transport")
    require(flow[1] == (3, 3, 0, 0) and flow[3] == (0, 0, F(3, 2), F(5, 2)),
            "example transfers")
    tables = tuple(map(deterministic, ((0, 1, 0, 1), (0, 0, 1, 1), (0, 0, 1, 0))))
    chains = check_lists(tables, (F(1, 2),) * 2)
    require(chains == ((0, 0, 0, 0), (0, 1, 2, 2), (1, 0, 1, 0), (1, 1, 3, 2)),
            "example chains")
    require(project((16, 0, 0, 12))[0] == (16, 4, 4, 4), "lattice example")
    require(project((0, 0, 0, 36))[0] == (9, 9, 9, 9), "replicated upper layer")

    # The first step of list 11 attains the factor 1/2 in the ratio condition.
    prior = profile(distribution(4, [(s, 1) for j, k, s, t in chains]))
    post = profile(distribution(4, [(s, 1) for j, k, s, t in chains if j == 1]))
    ratios = tuple(2 * prior.q[y][3] / post.q[y][3] for y in range(4))
    require(ratios == (2, 1, 2, 1), "teaching ratios")
    means, inverse = inverse_means(3, ratios)
    require(means == (F(3, 2), 1, F(3, 2), 1) and inverse == F(5, 6), "teaching means")
    alpha, _, cg = row_bound(tables[0], 1, 3, ratios)
    require(alpha == cg == F(1, 2), "teaching row")
    require(list_weights(tables) == (F(1, 16), F(1, 16), F(9, 64), F(1, 64)),
            "teaching weights")
    require(list_weights((((0, 0),),) * 3) == (0, 0, 0, 0), "zero total weight")

    # Separately feasible symbols can be impossible to read in nested sets.
    changed = (deterministic((0, 1, 0, 0)), tables[1], tables[2])
    require(check_lists(changed, (F(1, 2),) * 2) == chains[:-1], "nesting excludes 11")
    # With a high threshold the symbol costs more than the 2 ell allowance.
    nonempty, zero = deterministic((0,) + (1,) * 7), deterministic((0,) * 8)
    high = check_lists((nonempty, zero, zero), (F(7, 8), 1))
    require(high == ((0, 0, 0, 0), (1, 0, 7, 0)) and 8 ** 2 < 2 * 7 ** 2,
            "potential drop needed")
    print(f"masks 0,1,2,3   masses {mu} -> ({', '.join(map(str, q))})")
    print("lists and witnesses  " + "  ".join(f"{j}{k} [{s}->{t}]" for j, k, s, t in chains))


def main():
    examples()
    vectors, orders, layers = check_grid()
    require((vectors, orders, layers) == (349, 7899, 939), "grid coverage")
    print(f"transport  {vectors} mass vectors, {orders} ordered pairs, {layers} layer tests")
    couplings = check_shrinks()
    require(couplings == 3830, "coupling coverage")
    print(f"potential  {couplings} empirical couplings of three nested pairs")
    for s in range(16):
        channel(s)
    valid, boundary = check_inverses()
    require((valid, boundary) == (2126, 1929), "inverse-mean coverage")
    print(f"inverse    {valid} admissible arrays, {boundary} attaining the 1/2 ratio")
    families, empty, lists = check_tables()
    require((families, empty, lists) == (131328, 29049, 187024), "list coverage")
    print(f"lists      {families} families, {empty} empty, {lists} feasible lists")
    triples, positive, equalities = check_weighted()
    require((triples, positive, equalities) == (4168, 14552, 88), "weighted coverage")
    print(f"weighted   {triples} triples, {positive} positive weights, {equalities} sums equal to 1")
    print(f"targets    {check_increasing()} increasing functions on 0 to 4 bits")
    print("All finite checks passed with exact arithmetic.")


if __name__ == "__main__":
    main()
