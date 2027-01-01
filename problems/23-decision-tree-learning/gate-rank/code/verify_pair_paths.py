"""Exercises of the actual early scan, pair comparisons and priority replay."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from types import SimpleNamespace

import guards
import paired
import sandwich as sn
import slot_search as ss
from trees import bits, demand
from verify_gates import direct_primes
from verify_guards import audit
from verify_pair_votes import emit


def expanded():
    # Force the vote branch at threshold zero. Use a three-way low
    # majority with extra row a d H. The high child has a subcube
    # enabling set because the other two inputs have to be zero.
    for dual in (False, True):
        sign = 1-int(dual)
        parts = {1:1, 2:2, 4:4, 8:8, 16:112}
        def primal(x):
            return int((x & 7).bit_count() >= 2 or
                       ((x & 9) == 9 and (x & 112).bit_count() >= 2))
        def f(x):
            return 1-primal(127 ^ x) if dual else primal(x)
        table = tuple(map(f, range(128)))
        raw = tuple(tuple(sorted(direct_primes(table, b))) for b in (0, 1))
        outer = sn.quotient(raw, tuple(parts.values()))
        slots = {i: ss.direct(((i, None),)) for i in (1,2,4,8)}
        slots[16] = guards.explicit(
            lambda read: int(sum(read(i, 0) for i in (16,32,64)) >= 2), 3, Counter())
        pins = guards.matroid.pins(outer, raw, parts, 16)
        demand(pins is not None, 'expected activating pins')
        for label, priority in [('scan', None), ('priority', (16,*pins))]:
            counts, trace = Counter(), []
            program = paired.strategy(outer[sign], slots, sign, 7, counts,
                                      priority, threshold=0, events=trace)
            plan = guards.explicit(program,7,counts)
            seen = Counter()
            tree = guards.write(plan,127,7,seen)
            seen.update(cutoff=7,horizon=7)
            seen['error'] = '0'
            demand(audit(tree,7,f,seen,Fraction(0)) == 0, 'expanded truth table')
            events = Counter(e[0] for e in trace)
            if priority:
                demand(events['miss'], 'replayed pins absent')
            else:
                demand(events['vote'] and events['singleton'], 'mixed votes not exercised')
            emit(dual=dual, method=label, words=128, fee=plan.fee,
                 leaves=seen['leaves'], depth=seen['depth'], events=dict(events))

    # Actual threshold 128 * 2**3 = 1024. A mixed row uses one member
    # from each of 1025 low pairs. On the test word all those members
    # are one. The complementary members fail after the vote.
    n = 1025
    shared = sum(1 << (2*j) for j in range(n))
    pos = 1 << (2*n)
    slots = {i: ss.direct(((i, None),)) for i in bits(4**n-1)}
    # This is a local slot-response test. Supply the reply at the
    # abstract high interface rather than expanding its internals.
    slots[pos] = ss.Plan(0, 8)
    rows = tuple(3 << (2*j) for j in range(n))+(shared | pos,)
    for high in (0, 1):
        trace = []
        touched = set()
        def ask(source, guess):
            if source is slots[pos]:
                return high
            demand(source not in touched, 'repeated probe')
            touched.add(source)
            return int(bool(shared & source))
        play = paired.strategy(rows, slots, 1, 1, Counter(), events=trace)
        demand(play(ask) == high, 'vote result')
        # Each of the 1025 low pairs contributes one vote. The
        # mixed row also chooses two positions and votes for itself.
        demand(trace[0] == ('vote', shared | pos, n+2), 'default trigger')
        demand(len(touched) == 2*n, 'failed to inspect a pair')
        emit(example='default threshold', high=high, votes=n+2, slots=2*n+1,
             probes=len(touched), singletons=sum(e[0]=='singleton' for e in trace))



def stop_check(old=False):
    """A low-only term becomes true in a mixed scan and inside a vote."""
    slots = {i: ss.direct(((i, None),)) for i in bits(63)}
    slots[64] = ss.Plan(0, 6)
    for sign in (0,1):
        play = paired.strategy((3,69,74,112),slots,sign,3,Counter())
        plan = guards.explicit(play,3,Counter())
        node = plan.root
        order = []
        for _ in range(3):
            order.append(node.source)
            node = node.right if sign else node.left
        if old:
            print('Before fix', sign, order, node)
            continue
        demand(order == [1,4,2] and node == sign, 'unfinished positive exit')
        def read(i, guess):
            demand(isinstance(i, int), 'unexpected high call')
            asked.append(i)
            return sign
        asked = []
        answer = play(read)
        demand(asked==order and answer==sign, 'lost immediate terminal')
        # In a voting scan both members of a low row may be set
        # on different scans. Include a remaining unused bit.
        asked = []
        play = paired.strategy((3,69,74,112),slots,sign,3,Counter(),threshold=0)
        demand(play(read) == sign and asked==order,'delayed vote success')
        emit(example='immediate exit', orientation=sign, order=order,
             answer=answer, interruption=False)

    if old:
        return
    for horizon in (1,2):
        slots = {i:SimpleNamespace(fee=16) for i in (1,2)}
        events, data = [], Counter()
        probes = []
        def read(i):
            probes.append(i)
            return 0
        ans = paired.finish([1,3],slots,read,horizon,data,{1:1,2:1},2,events)
        demand(not ans and probes == [1], 'wrong answer on containment')
        demand(len(events) == 1 and events[0][0] == ('short' if horizon==1 else 'game'),
               'containment removed too early')
        emit(example='redundant enabled trace', horizon=horizon, probes=probes, events=events)


def graphs():
    # Intraclass edges of K_(v^2) have one new midpoint each.
    for v in (5, 6, 8, 9):
        m = v*v
        groups = [list(range(v*g, v*g+v)) for g in range(v)]
        stars, mid = [0]*m, []
        edges, halves = [], []
        def place(a, b):
            k = 1 << len(edges)
            edges.append((a,b))
            stars[a] |= k
            stars[b] |= k
            return k
        for a,b in combinations(range(m),2):
            if a//v != b//v:
                place(a,b)
            else:
                j = len(stars)
                stars.append(0)
                left, right = place(a,j), place(b,j)
                halves.append((a,b,left,right))
                mid.append(left | right)
        h = len(edges)
        demand(len(mid)==v*v*(v-1)//2 and h==m*(m-1)//2+len(mid), 'sizes')
        demand(all(row.bit_count()==m-1 for row in stars[:m]), 'star length')
        demand(sum(p.bit_count() for p in stars) == 2*h, 'read twice')
        slots = {1 << j:SimpleNamespace(fee=6) for j in range(h)}
        for index in (0, 1, v-1):
            chosen = set(g[index] for g in groups)
            # For each midpoint let the chosen endpoint retain its edge.
            # When neither is chosen, keep the larger endpoint.
            ones = sum(x if a in chosen else y for a,b,x,y in halves)
            trace, probes, data = [], set(), Counter()
            def read(i):
                demand(i not in probes,'repeated half edge')
                probes.add(i)
                return bool(i & ones)
            residual = paired.strip(stars,slots,read,data,trace)
            # A first zero leaves the other half UNREAD even if its
            # hypothetical value in the test word was one.
            touched = sum(probes)
            expect = {stars[a] & ~(ones & touched) for a in chosen}
            demand(set(residual)==expect, 'unexpected survivors')
            unknown = (sn.union(residual) & sn.union(mid)).bit_count()
            demand(unknown == index*v, 'lost an unread half edge')
            demand(len(trace)==len(mid) and set(p for _,p in trace)==set(mid), 'scan order')
            J = 2*len(mid)+v*(m-1)
            demand(len(probes)+sn.union(residual).bit_count() <= J, 'path bound')
            emit(v=v, vertices=m, midpoints=len(mid), edges=h, selected=index,
                 queries=len(probes), survivors=len(residual), unread=unknown,
                 distinct=sn.union(residual).bit_count(), limit=J)


def lifts():
    # The goal is a zero in each low pair. These are concrete comparisons
    # where an omitted probe has to be restored. Compute the tight reserve
    # over ALL subsets of high questions retained after pruning.
    tallies = Counter()
    for n in range(1, 5):
        area = (1 << n)-1
        for marks in product(range(1, area+1), repeat=2):
            for high in range(1 << n):
                # Ask all high questions. Probe both bits of every low
                # pair whose high part is true. Predict the first low bit
                # as zero, so the counterstrategy gives one then zero.
                forced = sum(high & p == p for p in marks)
                cap = max(sum(bool(p & i) for p in marks) for i in bits(area))
                for kept in range(1 << n):
                    for d in (1, 3):
                        charge = d*n + forced
                        q = charge-d*kept.bit_count()
                        k = kept.bit_count()
                        demand(len(marks) <= cap*(q+k), 'lifted debt')
                        tallies['rows'] += len(marks)
                        tallies['zero_paths'] += 1
                        tallies['charged_drops'] += int(len(marks) > cap*(k+forced))
                        tallies['overlap'] += bool(marks[0] & marks[1])
    demand(tallies['charged_drops'] > 0, 'no need to restore')
    emit(**tallies)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=('expanded', 'graphs', 'lifts', 'stop'))
    {'expanded': expanded, 'graphs': graphs, 'lifts': lifts, 'stop': stop_check}[p.parse_args().mode]()
