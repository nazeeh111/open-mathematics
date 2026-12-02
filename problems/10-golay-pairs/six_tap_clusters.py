"""Replay finite-word exclusions for the six-tap F17 rows retained by the prefix scan."""
from collections import Counter, deque
from functools import lru_cache
import gzip
from math import isqrt
from itertools import product
from pathlib import Path

P = 17
ROOT = 4
LETTERS = tuple(product((-1, 0, 1), repeat=2))
ZERO = (0, 0)


def transpose_cluster(polynomial, p, root):
    """Choose one tap in each reflected pair to form T with W=T+root*z^D*T*."""
    d = max(polynomial)
    selected = {}
    for j in sorted(polynomial):
        k = d-j
        if j >= k:
            continue
        low, high = polynomial[j], polynomial.get(k, 0)
        if high == root*low % p:
            selected[j] = low
        elif low == root*high % p:
            selected[k] = high
        else:
            return None
    if len(selected) != 3 or selected.get(0) != 1:
        return None
    rebuilt = selected.copy()
    for j, c in selected.items():
        assert d-j not in rebuilt
        rebuilt[d-j] = root*c % p
    assert rebuilt == polynomial
    _, r, s = sorted(selected)
    return r, s, selected[r], selected[s]


@lru_cache(maxsize=None)
def equal_spacing(p, root, c, b):
    """Full order-two ternary graph; endpoints are connected by two zero columns."""
    source = (ZERO, ZERO)
    pending = deque([source])
    nodes = {source}
    reverse = {}
    while pending:
        state = pending.popleft()
        (x1, y1), (x2, y2) = state
        for x, y in LETTERS:
            residual = b*x + root*y + c*(x1+root*y1) + x2 + root*b*y2
            if residual % p:
                continue
            target = ((x, y), state[0])
            reverse.setdefault(target, []).append(state)
            if target not in nodes:
                nodes.add(target)
                pending.append(target)
    core = {source}
    pending.append(source)
    while pending:
        for state in reverse[pending.popleft()]:
            if state not in core:
                core.add(state)
                pending.append(state)
    return len(nodes), len(core)


def cluster_reason(cluster):
    r, s, c, b = cluster
    if b not in (ROOT, P-ROOT):
        return "endpoint"
    if 2*r == s:
        assert equal_spacing(P, ROOT, c, b)[1] == 1
        return "equal gap"
    delta = c if 2*r < s else c*pow(ROOT, -1, P) % P
    assert delta not in {v % P for v in range(-2, 3)}
    return "first unpaired delay"


def farthest_prefix(polynomial, p, root, stop):
    """Visit all viable prefixes up to an explicit depth, counting each normalized node."""
    d = max(polynomial)
    delays = sorted((set(polynomial) | {d-i for i in polynomial}) - {0})
    terms = [(k, polynomial.get(d-k, 0), -root*polynomial.get(k, 0)) for k in delays]
    assert polynomial[0] == 1 and polynomial[d] == root
    calls = 0
    maximum = 0
    reached = False

    def visit(j, a, b):
        nonlocal calls, maximum, reached
        calls += 1
        maximum = max(maximum, j)
        if j == stop:
            reached = True
            return
        past = 0
        for k, u, v in terms:
            if k > j:
                break
            past += u*(1-2*((a>>(k-1)) & 1)) + v*(1-2*((b>>(k-1)) & 1))
        past %= p
        for x, y in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            if (root*(x-y) + past) % p == 0:
                visit(j+1, (a<<1) | (x<0), (b<<1) | (y<0))

    visit(1, 0, 0)
    return maximum, calls, reached


def check_signed_counts():
    """Verify every local implication used for |c|=2 in the all-gap proof."""
    for sigma, c in product((-1,1), (-2,2)):
        for u, y, old_u, old_y, future_u, past_y in product((-1,0,1), repeat=6):
            real = old_u-sigma*old_y+c*future_u
            imag = sigma*u+y+c*past_y
            if (real+ROOT*imag) % P:
                continue
            assert (real,imag)==(0,0) or sorted((abs(real),abs(imag)))==[1,4]
            single = bool(u) != bool(y)
            old_single = bool(old_u) != bool(old_y)
            plus = u != 0 and u == sigma*y
            old_minus = old_u != 0 and old_u == -sigma*old_y
            if single:
                assert old_minus
            else:
                assert bool(past_y) == plus
            if old_single:
                assert plus
            else:
                assert bool(future_u) == old_minus


def norm_primes(pairs):
    result = set()
    for x,y in pairs:
        norm = x*x+y*y
        if norm:
            result.update(p for p in range(5,norm+1,4) if norm%p==0
                          and all(p%j for j in range(2,isqrt(p)+1)))
    return result


def uniform_primes():
    # In a centered channel the middle lift is k*(sigma-i)/2.
    pairs = set()
    for sigma,k in product((-1,1),(-2,-1,1,2)):
        for old_u,old_y,u,y,cur_u,cur_y in product((-1,0,1),repeat=6):
            pairs.add((2*(old_u-sigma*old_y)+k*(sigma*u+y),
                       2*(sigma*cur_u+cur_y)+k*(sigma*y-u)))
    assert norm_primes(pairs)=={5,13,17}
    assert norm_primes(product(range(-4,5),repeat=2))=={5,13,17}
    for prime,root in ((13,5),(17,4)):
        for sigma,k in product((-1,1),(-2,-1,1,2)):
            c=k*(sigma-root)*pow(2,-1,prime)%prime
            assert c and equal_spacing(prime,root,c,sigma*root%prime)[1]==1


def controls():
    check_signed_counts()
    uniform_primes()
    # A finite nonzero ternary word for P=1+z+2z² at root 2 over F5.
    word = ((-1,1), (1,1), (1,1), (0,1), (-1,0), (1,0), (1,-1), (1,-1), (1,1))
    for j in range(len(word)+2):
        cols = [word[j-k] if 0 <= j-k < len(word) else ZERO for k in range(3)]
        (x,y),(x1,y1),(x2,y2) = cols
        assert (2*x+2*y+x1+2*y1+x2+4*y2) % 5 == 0
    assert equal_spacing(5, 2, 1, 2) == (81, 81)
    # A length-ten binary Golay word for a centered four-tap filter at root 3.
    a = (-1,-1,1,1,-1,1,-1,1,-1,-1)
    b = (-1,-1,1,-1,-1,-1,-1,-1,1,1)
    w = {0:1, 3:3, 4:3, 8:3}
    for j in range(len(a)+8):
        assert sum(w.get(8-k,0)*a[j-k]-3*w.get(k,0)*b[j-k]
                   for k in range(9) if 0<=j-k<len(a)) % 5 == 0
    assert all(sum(a[i]*a[i+k]+b[i]*b[i+k] for i in range(10-k))==0 for k in range(1,10))
    assert farthest_prefix(w, 5, 3, 12)[2]
    # Test every possible nonzero middle coefficient in the equal-spacing lemma.
    assert all(equal_spacing(17,4,c,b)[1]==1 for c in range(1,17) for b in (4,13))


def check(path):
    controls()
    counts = Counter()
    raw = Counter()
    outliers = {}
    shapes = set()
    reports = {}
    opener = gzip.open if path.suffix == '.gz' else open
    with opener(path, 'rt') as stream:
        for line in stream:
            tag, *strings = line.split()
            nums = tuple(map(int, strings))
            if tag == 'degree':
                d, tested, retained, capped = nums
                assert d not in reports and 0 <= retained == capped <= tested
                reports[d] = retained
                continue
            assert tag == 'survivor' and len(nums)==12 and nums[-1]==40001
            d, r, s, t, u = nums[:5]
            taps = (0,r,s,t,u,d)
            coeff = nums[5:11]
            key = taps, coeff
            assert key not in shapes and 0<r<s<t<u<d and all(0<x<P for x in coeff)
            shapes.add(key)
            raw[d] += 1
            polynomial = dict(zip(taps, coeff))
            cluster = transpose_cluster(polynomial, P, ROOT)
            if cluster is None:
                assert taps==(0,7,13,14,20,27)
                maximum,calls,reached = farthest_prefix(polynomial, P, ROOT, 23)
                assert not reached
                outliers[coeff] = maximum,calls
                counts['finite prefix'] += 1
            else:
                reason = cluster_reason(cluster)
                swapped = cluster[0:2] != (r,s)
                counts['reselected equal gap' if swapped and reason=='equal gap' else reason] += 1
    assert set(reports)==set(range(5,28)) and all(reports[d]==raw[d] for d in reports)
    assert counts=={'endpoint':6272,'first unpaired delay':2064,'equal gap':232,
                    'reselected equal gap':6,'finite prefix':4}
    assert sorted(outliers.values())==[(21,40959)]*2+[(22,43007)]*2
    return counts,outliers


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run the checker with Python assertions enabled.')
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('log',nargs='?',type=Path,default=Path(__file__).parent/'certificates/six-degree17-capped.log.gz')
    counts, exc=check(cli.parse_args().log)
    print(dict(counts))
    for w, pair in sorted(exc.items()):
        print(w,'maximum prefix and nodes',pair)
