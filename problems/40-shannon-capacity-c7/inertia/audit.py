"""Independent check of the seven-cycle moment identities.

Run with python3 -B audit.py.
Only the printed indices and accompanying weights are inputs to this calculation.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent
A = tuple(range(7))
N = 10


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_pin(name, sha):
    path = ROOT/name
    if name=='types.tex' and not path.is_file():
        path = ROOT.parent/name
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == sha, name + ' digest mismatch')
    return raw.decode()


def read_types():
    # The increasing positions of the six separators in a 16-slot sequence
    # have the same lexicographic order as their vectors of intervening gaps.
    types = []
    for bars in itertools.combinations(range(16), 6):
        t = tuple(b - a - 1 for a, b in zip((-1,) + bars, bars + (16,)))
        require(sum(t) == N and min(t) >= 0 and (not types or t > types[-1]), t)
        types.append(t)
    require(len(types) == 8008, 'composition count')
    source = read_pin('types.tex', '476d367c0a8d9b090d6e42d8a22be0636fb463660c80b624a3b4315e35206ae5')
    body = source.split(r'\begin{verbatim}')[1].split(r'\end{verbatim}')[0].strip()
    lists = []
    for i, group in enumerate(body.split('\n\n'), 1):
        tag, *indices = map(int, group.split())
        require(i == tag and len(indices) == len(set(indices)) == 66, i)
        require(0 <= min(indices) and max(indices) < 8008, 'invalid index')
        lists.append([types[j] for j in indices])
    require(len(lists) == 9, 'list count')
    return types, lists


def weight_bound(den, rows):
    # f is strictly increasing on [1,2]. A fixed rational enclosure and
    # |(u+v*x+w*x*x)'| <= |v|+4|w| bound each coefficient from below.
    scale, lo = 10**15, 1246979603717467
    def f(x):
        return x**3 + x*x*scale - 2*x*scale**2 - scale**3
    require(f(lo) < 0 < f(lo+1) and scale < lo < lo+1 < 2*scale, 'root interval')
    require(type(den) is int and den > 0 and len(rows) == 66, 'invalid weights')
    lower = []
    for u, v, w in rows:
        require(all(type(x) is int for x in (u, v, w)), 'noninteger weight input')
        n = u*scale**2 + v*lo*scale + w*lo**2 - (abs(v)+4*abs(w))*scale
        require(n > 0, 'positivity failed')
        lower.append(n // (den*scale))   # floor lower bound in units of 10^-15
    return min(lower)


# Assign all 3^10 frequency words to their orbits under position permutations.
# Digit order is zero, positive, negative, least significant position first.
ORBITS = [(i,j) for i in range(N+1) for j in range(N+1-i)]
ORBIT_ID = {ij: k for k, ij in enumerate(ORBITS)}
FREQUENCIES = [ORBIT_ID[z.count(1), z.count(-1)]
               for z in itertools.product((0,1,-1), repeat=N)]
MULT = [math.comb(N,i)*math.comb(N-i,j) for i,j in ORBITS]


def character_sums(t):
    # For a fixed ordering of the multiset, enumerate every frequency word
    # and tabulate its dot product modulo 7. No cubic-field operations here.
    dots = [0]
    for letter, count in enumerate(t):
        for _ in range(count):
            dots = dots + [(x+letter)%7 for x in dots] + [(x-letter)%7 for x in dots]
    require(len(dots) == len(FREQUENCIES) == 3**N, 'frequency enumeration')
    table = [[0]*7 for _ in ORBITS]
    # Reversing digit order has no effect on orbit IDs.
    for orbit, residue in zip(FREQUENCIES, dots):
        table[orbit][residue] += 1
    require(list(map(sum, table)) == MULT, 'frequency multiplicity')
    return table


def moment_check(tables, den, rows):
    # The coefficient u+v*rho+w*rho^2 lifts to seven cyclic coefficients.
    # For each orbit, clear the denominator and subtract the target sum.
    # Evaluation at a primitive seventh root is zero if all seven entries
    # are equal (the cyclotomic relation 1+z+...+z^6=0).
    require(len(tables) == len(rows) == len(ORBITS) == 66, 'dimension')
    residuals = [[0]*7 for _ in ORBITS]
    residuals[0][0] = -den
    for table, (u,v,w) in zip(tables, rows):
        weight = [u+2*w, v, w, 0, 0, w, v]
        for out, counts in zip(residuals, table):
            for j, n in enumerate(counts):
                if n:
                    for k, c in enumerate(weight):
                        out[(j+k)%7] += c*n
    for orbit, vec in zip(ORBITS, residuals):
        require(len(set(vec)) == 1, ('character residual', orbit, vec))
    return sum(MULT)


def determinant(tables, prime, z):
    # A nonzero determinant after Z[zeta_7] -> F_p, zeta_7 -> z, proves
    # nonsingularity over the complex numbers. Columns and rows are swapped.
    require(all(prime % n for n in range(2, math.isqrt(prime)+1)), 'prime')
    require(1 < z < prime and pow(z,7,prime) == 1, 'seventh root mod p')
    powers = [pow(z,j,prime) for j in A]
    matrix = [[sum(x*y for x,y in zip(counts,powers)) % prime
               for counts in table] for table in tables]
    det = 1
    for col in range(66):
        row = next((i for i in range(col,66) if matrix[i][col]), None)
        if row is None:
            return 0
        if row != col:
            matrix[row], matrix[col] = matrix[col], matrix[row]
            det = -det
        pivot = matrix[col]
        det = det*pivot[col] % prime
        inv = pow(pivot[col], prime-2, prime)
        require(inv*pivot[col] % prime == 1, 'bad inverse')
        for i in range(col+1,66):
            v = matrix[i]
            m = inv*v[col] % prime
            for j in range(col,66):
                v[j] = (v[j] - m*pivot[j]) % prime
    return det


def test_moments(lists):
    weights = json.loads(read_pin('weights.json', 'e612e42eae26941d16f2187a8d42d0ec8bfdcd59fecf0b13205c0c27db944257'))
    require(len(weights) == len(lists), 'weight group count')
    db = {}
    for i, (group,(den,rows)) in enumerate(zip(lists,weights), 1):
        bound = weight_bound(den, rows)
        for t in group:
            if t not in db:
                db[t] = character_sums(t)
        tables = [db[t] for t in group]
        n = moment_check(tables, den, rows)
        for prime, z in [(29,7), (43,4), (71,20)]:
            if pow(z,7,prime) != 1:
                continue
            det = determinant(tables, prime, z)
            if det:
                break
        require(det, ('determinant unverified', i))
        print(f'Rule {i}: {n} characters, all 66 weights >= {bound}/10^15, '
              f'determinant = {det} mod {prime} at z={z}', flush=True)
    print(f'{len(db)} distinct types, {len(db)*3**N} dot products tabulated')


# A maximum is positive (take uniform p). On the relative interior of its
# own face, each positive block has a common p = v/(10*l) by stationarity
# under the constraint sum(l*p) = 1. A zero tail must have v = 0.
# Enumerate all 2^6 faces given by adjacent equality choices, allowing a
# zero final block. Every retained point is feasible, so the maximum is exact.
PARTITIONS = [tuple(j for j in range(1,7) if mask & (1 << (j-1))) + (7,)
              for mask in range(64)]
UNIT = math.lcm(*range(1,8))
LIMIT = (N*UNIT//5)**N


def scaled_maximum(t):
    prefix = [0] + list(itertools.accumulate(t))
    best = 0
    for ends in PARTITIONS:
        i, prev, val = 0, N*UNIT, 1
        for j in ends:
            v = prefix[j] - prefix[i]
            q = v*(UNIT//(j-i))
            if q > prev:
                break
            val *= q**v
            i, prev = j, q
        else:
            best = max(best, val)
    require(best >= (N*UNIT//7)**N, 'uniform point omitted')
    return best


def triangles():
    # At sorted letters a,b,c use weights proportional to
    # sin(2pi*(c-b)/7), sin(2pi*(a-c)/7), sin(2pi*(b-a)/7).
    # Positive sine holds exactly for residues 1,2,3. Check cancellation
    # after multiplying by 2i as a formal signed sum modulo z^7-1.
    accepted = set()
    for a,b,c in itertools.combinations(A,3):
        diffs = [(c-b)%7,(a-c)%7,(b-a)%7]
        if all(j in (1,2,3) for j in diffs):
            values = [0]*7
            for x,y in zip((a,b,c),diffs):
                values[(x+y)%7] += 1
                values[(x-y)%7] -= 1
            require(not any(values), 'triangle')
            accepted.add(frozenset((a,b,c)))
    return accepted


def test_orders(types, lists):
    scores = {t:scaled_maximum(t) for t in types}
    safe = {t for t, val in scores.items() if val <= LIMIT}
    print('Compositions tested:', len(scores), 'safe:', len(safe),
          'at equality:', sum(x == LIMIT for x in scores.values()))
    orders = set(itertools.permutations(A))
    tri = triangles()
    covered = {p for p in orders if frozenset(p[-3:]) in tri}
    print('Triangles:', len(tri), 'labeled orders:', len(covered))
    require(len(covered) == 144*14, 'triangle count')
    new_counts = []
    for i, group in enumerate(lists, 1):
        direct = [p for p in orders if all(tuple(t[x] for x in p) in safe for t in group)]
        # Push letters forward by the same dihedral map for an entire list.
        images = {tuple((b+sgn*x)%7 for x in p) for p in direct for b in A for sgn in (-1,1)}
        fresh = images - covered
        covered |= images
        print(f'Rule {i}: {len(direct)} direct, {len(images)} after relabeling, '
              f'{len(fresh)} new, {len(orders-covered)} remaining')
        new_counts.append(len(fresh))
    require(len(orders) == 5040 and orders == covered, ('uncovered', orders-covered))
    require(new_counts == [14*n for n in (144,36,12,12,6,2,2,1,1)], new_counts)


if __name__ == '__main__':
    types, lists = read_types()
    test_moments(lists)
    test_orders(types, lists)
    print('PASS')
