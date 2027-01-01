"""Compare virtual play with complete truth tables on mixed lists and calls."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from fractions import Fraction

import bounded
import slot_search as ss
from trees import bits, demand
from verify import functions
from verify_gates import direct_primes
from verify_guards import audit
from verify_pair_votes import emit


def rank(table, weights):
    """Optimal weighted prediction rank from a list of 0/1 labels."""
    @cache
    def value(labels, names):
        if min(labels)==max(labels):
            return 0
        best = None
        for j,i in enumerate(names):
            rest = names[:j]+names[j+1:]
            a,b = [value(tuple(y for x,y in enumerate(labels) if x>>j&1==z),rest)
                   for z in (0,1)]
            score = weights[i]+max(a,b)+(a==b)
            best = score if best is None else min(score,best)
        return best
    return value(table,tuple(weights))


def bundle(kind):
    # H denotes a nonchain reduced to a bit with an additional price.
    blocks,lookup,weights = {},{},{}
    n = 0
    for j,ch in enumerate(kind):
        i = 1 << j
        raw = 1 << n
        if ch=='H':
            blocks[i] = ss.Plan(None,4)
            lookup[blocks[i]] = raw
            weights[raw] = 1
            n += 1
        else:
            line = {'a':[None],'b':[0,None],'c':[1,None],
                    'd':[1,0,None],'e':[0,1,None]}[ch]
            block = tuple((raw<<k,s) for k,s in enumerate(line))
            blocks[i] = ss.direct(block)
            weights.update({x:0 for x,_ in block})
            n += len(line)
    return n,blocks,lookup,weights


def selector(word, child, lookup):
    if not child.chain:
        return int(bool(lookup[child]&word))
    for i,stop in child.chain:
        b = int(bool(word&i))
        if stop is None or stop==b:
            return b
    raise ValueError('missing literal')


def check(tab, kind, sign, width, counts):
    rows = direct_primes(tab,sign)
    n,slots,keys,weights = bundle(kind)
    answers = tuple(tab[sum(i for i,child in slots.items() if selector(x,child,keys))]
                    for x in range(1 << n))
    r = rank(answers,weights)
    engine = bounded.Game(rows,slots,sign,n+1,n+1,3,4,width=width,stats=counts)
    solved = engine.solve()
    demand(solved is not None and solved[0] <= 2*engine.flag*r,'rank comparison')
    for x,expected in enumerate(answers):
        log = []
        known = {}
        def probe(source,b):
            if source not in known:
                i = keys[source] if source in keys else source
                known[source] = int(bool(x&i))
            return known[source]
        label = engine.run(solved[1],probe,log)
        demand(label==expected,'wrong reply')
        counts['words'] += 1
        for k,_ in log:
            counts['used_'+k] += 1
    counts['rank_tests'] += 1


def mixed():
    for kinds in [('cHa','Hbe','cad','HdH','bca','daa'),
                  ('aHac','abda','eaaH','acHH')]:
        m = len(kinds[0])
        counts = Counter()
        for index,f in enumerate(functions(m)):
            tab = tuple(f>>x&1 for x in range(1<<m))
            if min(tab)==max(tab):
                continue
            counts['functions'] += 1
            for k in kinds:
                for sign in (0,1):
                    # A deliberately lower threshold also exercises the
                    # transition on very small boards. No fee claim uses it.
                    check(tab,k,sign,None if index%2 else 1,counts)
        emit(arity=m, **counts)


def scan():
    # v=UV qualifies at scale 16 only after the two requests.
    # Inspect the actual scan, a C list and a merged H call together.
    n,slots,keys,weights = bundle('HHHacH')
    for j,price in enumerate((32,32,20,None,None,20)):
        if price:
            slots[1<<j].fee=price
    for x in range(1<<n):
        engine = bounded.Game((1,2,12,24,48),slots,1,18,27,9,4,ratio=1)
        state = engine.start
        for i in (1,2):
            state = engine.advance(state,i,0,weight=8,credit=8)
            if i==1:
                demand(engine.scan(state) is None,'unexpected early scan')
                state = engine.release(state)
        demand(state.level==16,'scale crossing')
        test,options = engine.scan(state)
        demand(test[1:3]==((8,),(16,)),'P then C')
        lookup = lambda source,guess: int(bool((keys[source] if source in keys else source)&x))
        got = engine.reply(test,lookup)
        a,b = [selector(x,slots[j],keys) for j in (8,16)]
        demand(got==(8 if not a else 16 if not b else 0),'scan answer')
        after = next(s for j,_,s in options if j==got)
        if got==16:
            demand(after.ones==8 and engine.release(after).rows==(4,),'surviving pin')
    emit(raw=n, words=1<<n, scale=16)


def example():
    for k in [4,5]:
        n = 3*k
        size = 126 if k==4 else 6**5
        def target(x):
            groups = [(x>>(3*i)&7).bit_count()>=2 for i in range(k)]
            return int(any(a and b for a,b in zip(groups,groups[1:])))
        for eps in (Fraction(1,2<<n),Fraction(1,16)):
            info,trace,seen = {},[],set()
            def ask(x):
                demand(x not in seen and 0<=x<1<<n,'invalid query')
                seen.add(x)
                return target(x)
            tree = bounded.learn(n,size,eps,ask,info,trace=trace)
            errors = audit(tree,n,target,info,eps)
            demand(len(seen)==info['queries'] and trace[-1][2]=='ordinary','unexpected plan')
            emit(bits=n,queries=len(seen),epsilon=str(eps),size=size,words=1<<n,
                 mistakes=errors,leaves=info['leaves'],depth=info['depth'],
                 boards=info['boards'],trace=trace[-1])


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('mode',choices=('mixed','scan','example'))
    {'mixed':mixed,'scan':scan,'example':example}[cli.parse_args().mode]()
