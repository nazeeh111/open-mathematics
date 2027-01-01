"""Finite tests of scan discovery, order calibration and physical expansion."""
from argparse import ArgumentParser
from collections import Counter
from itertools import permutations, product
from random import Random

from scan_order import Shape, calibrate, learn, slots
from trees import bits, demand, leaves, summary
from verify_pair_votes import emit
from verify_scores import gate


def example(seed=7, draws=12000):
    """A shuffled 33-bit miniature. The numerical shape and sample
    settings are given. No partition, trial name or order is given.
    """
    k,l,m,a = 8,3,6,2
    q = Shape(k,l,0,a,0,m)
    n = k*l+k+1
    names = list(bits((1 << n)-1))
    Random(19).shuffle(names)
    trials = [tuple(names[i*l:(i+1)*l]) for i in range(k)]
    data = names[k*l:-1]
    last = names[-1]
    marks = sum(row[0] for row in trials)
    pairs = [sum(row[:2]) for row in trials]
    triples = [sum(row) for row in trials]

    def ask(x):
        t = (x & marks).bit_count()
        if t < a:
            return 0
        total = k+t
        hits = 0
        majority = 0
        for i,p in enumerate(pairs):
            if x & p == p:
                total += 1
                if x & triples[i] == triples[i]:
                    hits += 1
                    majority = data[i]
        if hits >= 2 or total > q.cap:
            return int(t > a or bool(x & last))
        return int(t > a and bool(x & majority))

    def check_label(x):
        # Independent evaluator follows the actual order of the scan.
        t = 0
        yes = []
        count = 0
        for j,row in enumerate(trials):
            t += bool(x & row[0])
            for z in row:
                count += 1
                if not x & z:
                    break
            else:
                yes.append(j)
        if t < a:
            return 0
        if t == a:
            return int((count > q.cap or len(yes) > 1) and bool(x & last))
        if count > q.cap or len(yes) > 1:
            return 1
        return int(len(yes) == 1 and bool(x & data[yes[0]]))

    stats = Counter()
    answer = learn(n,1 << (q.cap+1),ask,guesses=[q],samples=(draws,384,96),
                   rng=Random(seed),stats=stats)
    demand(answer is not None, 'shape failed '+str(stats))
    covered = tested = 0
    for seen,ones,label in leaves(answer):
        for corner in (ones, ones | (((1 << n)-1) ^ seen)):
            demand(label == check_label(corner) == ask(corner), 'extreme mismatch')
            tested += 1
        covered += 1 << (n-seen.bit_count())
    size,depth = summary(answer)
    demand(covered == 1 << n and size*2 == tested and depth <= q.cap+1,'coverage')
    emit(n=n,scope='small-shape',seed=seed,draws=draws,cap=q.cap,words=covered,
         leaves=size,depth=depth,corner_tests=tested,info=stats)


def compare():
    """All first-row permutations, including a hidden first slot.
    Other rows have fresh independent permutations on every run.
    """
    rng = Random(109)
    k,a,m = 6,2,4
    for l in range(3,7):
        shape = Shape(k,l,0,a,0,m)
        n = k*l
        plain = [tuple(1 << (l*i+j) for j in range(l)) for i in range(k)]
        amount = 0
        scanned = Counter()
        for perm in permutations(plain[0]):
            hidden = (perm, *(tuple(rng.sample(t,l)) for t in plain[1:]))

            def ask(x):
                t = sum(bool(x & row[0]) for row in hidden)
                # All data positions set to zero in the comparisons.
                if t <= a:
                    return 0
                yes = 0
                total = 0
                for row in hidden:
                    for p in row:
                        total += 1
                        if not p & x:
                            break
                    else:
                        yes += 1
                return int(total > shape.cap or yes >= 2)

            observed = calibrate(n,ask,plain,shape,rng,2000,scanned)
            demand(hidden == observed,'order mismatch')
            amount += 1
        # Independently enumerate the complete distribution of X.
        x = Counter(map(sum,product(range(l-1),repeat=m)))
        mid = m*(l-2)//2
        hits = [x[mid-v] for v in range(l-2)]
        bound = ((m-2)*(l-2)//2+1)*(l-1)**2
        demand(min(hits)*bound >= (l-1)**m,'midpoint probability')
        emit(length=l, permutations=amount, recovered=k*amount, adjacent=hits,
             denominator=(l-1)**m, backgrounds=scanned['backgrounds'])


def factor():
    # Inspect a disjoint pair of nontrivial gates under a shuffled wiring.
    n = 20
    layout = list(bits((1 << n)-1))
    rand = Random(901)
    rand.shuffle(layout)
    masks = [sum(layout[:10]),sum(layout[10:])]

    def restrict(x,which):
        names = layout[10*which:10*which+10]
        return int(gate(sum(1 << j for j,i in enumerate(names) if x & i)))

    def oracle(x):
        return restrict(x,0) & restrict(x,1)

    q = Shape(1,2,1,0,0,0)
    stats = Counter()
    actual = slots(n,oracle,(1 << n)-1,q,rand,1,stats)
    demand(set(masks) == set(actual),'factor partition')
    for j,p in enumerate(masks):
        demand(len(actual[p]) == 1024 and
               all(restrict(x,j) == y for x,y in actual[p].items()),'factor mismatch')
    emit(words=1 << n, factors=list(sorted(actual)), tested=2048)


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('mode',choices=('example','orders','factor'))
    args = cli.parse_args()
    dict(example=example, orders=compare, factor=factor)[args.mode]()
