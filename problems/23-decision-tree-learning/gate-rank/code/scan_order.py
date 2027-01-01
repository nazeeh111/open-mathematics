"""Learn an interrupted scan without the hidden order (Python 3.10+).

Membership queries take an integer word and return 0 or 1. A successful
fit is exact under monotonicity even if discovery used a wrong guess.
The default parameters are for the asymptotic theorem. Optional smaller
sample counts and a restricted shape list are for reproducible tests.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from random import SystemRandom

from frequency import assemble, learn as fit_ends
from trees import bits, demand


class Miss(Exception):
    """A local shape or proposed partition did not work."""


def check(test):
    if not test:
        raise Miss


@dataclass(frozen=True)
class Shape:
    k: int           # trials
    length: int      # logical slots per trial
    height: int      # 10**height physical bits per slot
    layer: int       # a
    skipped: int     # size of the band preceding the trials
    fillers: int     # m, even

    @property
    def cap(self):
        return 2*self.k+self.fillers*(self.length-2)//2


def shapes(n, log_size):
    """Known asymptotic scale. Do not loop through huge guesses for 10^h."""
    for k in range(3,n//3+1):
        for length in range(3,n//k+1):
            m = 2*((6*k+length-3)//(length-2))
            if m >= k:
                continue
            h = 0
            while k*length*10**h <= n:
                room = n-k*length*10**h
                if (2*k+m*(length-2)//2)*10**h <= 24*log_size:
                    for a in range(k):
                        for skipped in range(room+1):
                            yield Shape(k,length,h,a,skipped,m)
                h += 1


def components(vertices, edges):
    """Connected components of a graph on singleton masks."""
    group = {i:i for i in bits(vertices)}
    for u,v in edges:
        mask = group[u] | group[v]
        for i in bits(mask):
            group[i] = mask
    return tuple(sorted(set(group.values())))


def locate(n, oracle, shape, rand, draws, count):
    full = (1 << n)-1
    k, width = shape.k, shape.length*10**shape.height
    names = tuple(bits(full))
    tally = Counter()
    for _ in range(draws):
        x = rand.getrandbits(n)
        y = oracle(x)
        for i in names:
            tally[i] += y != oracle(x ^ i)
    order = sorted(names,key=lambda i:(-tally[i],i))
    band = order[shape.skipped:shape.skipped+k*width]
    check(len(band) == k*width)
    pairs = tuple(combinations(band,2))
    hits = Counter()
    for _ in range(draws):
        x = rand.getrandbits(n)
        y = oracle(x)
        one = {i:oracle(x ^ i) for i in band}
        for i,j in pairs:
            if y + oracle(x ^ i ^ j) != one[i] + one[j]:
                hits[i,j] += 1
    count['pair_samples'] += draws
    # Above k^(-3/2). With a monotone oracle the mixed difference
    # is nonzero exactly for a two-variable AND or OR.
    edges = [(i,j) for i,j in pairs if hits[i,j]**2*k**3 > draws**2]
    cells = components(sum(band),edges)
    if len(cells) != k or any(x.bit_count() != width for x in cells):
        # A finite-size option. Add edges by decreasing counts until
        # k components remain. Correctness is still checked at the ends.
        count['alternate_thresholds'] += 1
        links = []
        for pair in sorted(pairs,key=hits.get,reverse=True):
            links.append(pair)
            cells = components(sum(band),links)
            if len(cells) <= k:
                break
    check(len(cells) == k and all(x.bit_count() == width for x in cells))
    return cells


def assignments(mask):
    """Return all subsets, using the lowest mask bit as index bit zero."""
    small = [0]
    for i in bits(mask):
        small.extend([x|i for x in small])
    return small


def slots(n, oracle, mask, shape, rand, draws, count):
    """Vote on a full truth table. Omit constant restrictions by corners."""
    words = assignments(mask)
    votes = Counter()
    for _ in range(draws):
        x = rand.getrandbits(n) & ~mask
        if not oracle(x) and oracle(x | mask):
            count['tables'] += 1
            votes[bytes(oracle(x | y) for y in words)] += 1
    check(votes)
    table = votes.most_common(1)[0][0]
    cols = tuple(bits(mask))
    position = {i:j for j,i in enumerate(cols)}
    # Maximal zeros describe the connected components of an AND product.
    edges = []
    for j,w in enumerate(words):
        if table[j]:
            continue
        zeros = tuple(bits(mask ^ w))
        if all(table[j | (1 << position[i])] for i in zeros):
            edges.extend((zeros[0],i) for i in zeros[1:])
    parts = components(mask,edges)
    check(len(parts) == shape.length and
          all(p.bit_count() == 10**shape.height for p in parts))
    at = dict(zip(words,table))
    factors = {}
    for p in parts:
        factor = {v:at[v | (mask ^ p)] for v in assignments(p)}
        check(not factor[0] and factor[p])
        factors[p] = factor
    check(all(at[w] == all(factors[p][w & p] for p in parts) for w in words))
    return factors


def choose_uniform(rand, size, n):
    """Exact conditional on success. The rejection loop is bounded."""
    for _ in range(n):
        x = rand.getrandbits((size-1).bit_length())
        if x < size:
            return x
    raise Miss


def calibrate(n, oracle, groups, shape, rand, draws, count):
    """Only unlabeled slot partitions enter. The algorithm obtains marks
    and all comparisons by issuing queries at physical corner inputs.
    """
    marks = []
    suffixes = []
    for i,group in enumerate(groups):
        others = groups[:i]+groups[i+1:]
        fixed = sum(sum(row) for row in others[:shape.layer])
        hits = [p for p in group if oracle(fixed | p)]
        check(len(hits) == 1)
        marks.append(hits[0])
        suffixes.append([p for p in group if p != hits[0]])
    rows = []
    for i,suffix in enumerate(suffixes):
        others = suffixes[:i]+suffixes[i+1:]
        fillers = others[:shape.fillers]
        all_but = sum(marks)+sum(suffix)+sum(sum(row) for row in fillers)
        tally = dict.fromkeys(suffix,0)
        for _ in range(draws):
            x = all_but
            for row in fillers:
                x ^= row[choose_uniform(rand,len(row),n)]
            count['backgrounds'] += 1
            for p in suffix:
                tally[p] += oracle(x ^ p)
            if len(set(tally.values())) == len(suffix):
                break
        check(len(set(tally.values())) == len(suffix))
        rows.append((marks[i],*sorted(suffix,key=tally.get)))
    return tuple(rows)


def compile_scan(n, oracle, order, factors, cap, log_size, rand, count):
    """Build a physical tree, resuming the ordinary rank learner at
    each end. Literal tables and identical answers still incur all copies.
    """
    full = (1 << n)-1
    marks = tuple(row[0] for row in order)
    after = {x:y for row in order for x,y in zip(row,row[1:])}
    words = {x:assignments(x) for x in factors}

    def search(queue, used, ones, steps):
        if not queue or steps == cap:
            count['ends'] += 1
            # Run the end learner on the original word length. Inactive
            # positions are dummy variables and cannot change a label.
            def value(x):
                return oracle(ones | (x & ~used))
            t = None
            for _ in range(50*log_size):
                t = fit_ends(n,8*log_size,Fraction(1,n*n),value,rng=rand)
                if t is not None:
                    break
            check(t is not None)
            # Remove tests of unused copies of pinned positions.
            pending = [(t,0)]
            built = []
            while pending:
                u,done = pending.pop()
                if isinstance(u,int):
                    built.append(u)
                elif done:
                    right = built.pop()
                    left = built.pop()
                    built.append(type(u)(u.bit,left,right))
                elif u.bit & used:
                    pending.append((u.high if u.bit & ones else u.low,0))
                else:
                    pending.extend(((u,1),(u.high,0),(u.low,0)))
            check(len(built) == 1)
            return built[0]
        x = queue[0]
        check(x & used == 0 and x & full == x)
        next_used = used | x
        check(next_used.bit_count() <= 24*log_size)
        children = []
        for word in words[x]:
            more = (after[x],) if x in after and factors[x][word] else ()
            # Finish all marks first. A queue can interleave suffixes.
            child = yield queue[1:]+more, next_used, ones|word, steps+1
            children.append(child)
        return assemble(tuple(bits(x)),children)

    stack = [search(marks,0,0,0)]
    ans = None
    while stack:
        try:
            todo = stack[-1].send(ans)
            stack.append(search(*todo))
            ans = None
        except StopIteration as done:
            stack.pop()
            ans = done.value
    return ans


def learn(n, s, ask, *, guesses=None, samples=None, rng=None, stats=None):
    """No formula inputs. Return an exact tree or None on exhaustion.

    The probability statement uses the default guesses and sample caps
    and independent fair oracle experiments. Smaller diagnostics may pass
    (pair trials, exterior draws, calibration backgrounds) as 'samples'.
    Guesses contain only numerical bounds. No variable names are accepted.
    """
    demand(n >= 1 and s >= 1,'dimension or leaf count')
    log_size = (2*s-1).bit_length()
    rand = SystemRandom() if rng is None else rng
    counts = Counter()
    attempts = shapes(n,log_size) if guesses is None else guesses
    pair,ext,background = (100*n**5,n**2,n**5) if samples is None else samples
    demand(min(pair,ext,background) >= 1,'sample counts')

    @lru_cache(maxsize=65536)
    def query(x):
        demand(0 <= x < 1 << n,'query outside cube')
        y = ask(x)
        demand(y in (0,1),'non-Boolean answer')
        return int(y)

    result = None
    for shape in attempts:
        counts['guesses'] += 1
        k,l,h,m = shape.k,shape.length,shape.height,shape.fillers
        try:
            check(3 <= k <= n and 3 <= l <= n and 0 <= h <= n.bit_length())
            check(0 <= shape.layer < k and 2 <= m < k and m % 2 == 0)
            check(0 <= shape.skipped <= n-k*l*10**h)
            check(l*10**h <= 24*log_size and shape.cap*10**h <= 24*log_size)
            cells = locate(n,query,shape,rand,pair,counts)
            counts['partitioned'] += 1
            groups = [slots(n,query,x,shape,rand,ext,counts) for x in cells]
            counts['factored'] += 1
            order = calibrate(n,query,groups,shape,rand,background,counts)
            counts['calibrated'] += 1
            factors = {p:row[p] for row in groups for p in row}
            result = compile_scan(n,query,order,factors,shape.cap,log_size,rand,counts)
            break
        except Miss:
            continue
    counts['queries'] = query.cache_info().misses
    if stats is not None:
        stats.update(counts)
    return result
