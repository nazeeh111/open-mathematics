"""Replay two histories with one common logical state and different raw caches.

The full test uses the proof threshold at occurrence two. A second test
uses a short row to make the distinction easy to inspect by hand.
"""
from collections import Counter
from argparse import ArgumentParser

import bounded
import guards
import slot_search as ss
from trees import bits, demand
from verify_pair_votes import emit


def build(width):
    """Each of the two centers has a trigger and width-1 spokes."""
    data = {}
    rows = []
    def fresh(name):
        data[name] = 1 << len(data)
        return data[name]
    for j in 'AB':
        z = fresh(j+'z')
        x = fresh(j+'x')
        a = [fresh(j+str(k)) for k in range(width-1)]
        rows.append(x|sum(a))
        for k,i in enumerate(a):
            rows.append(i | (z if k in (0,2) else fresh(j+'b'+str(k))))
    slots = {i:ss.direct(((i,None),)) for i in data.values()}
    return data,rows,slots


def history(width):
    names, rows, slots = build(width)
    rev = {v:k for k,v in names.items()}
    exact = width == bounded.width_limit(2)
    game = bounded.Game(rows,slots,1,9,1024,32,4,width=None if exact else width)
    demand(game.degree == 2 and game.width == width, 'threshold setup')
    rows_a = tuple(v for v in game.start.rows if v & names['Ax'])
    rows_b = tuple(v for v in game.start.rows if v & names['Bx'])
    batch_a = ('batch',names['Ax'],1,rows_a)
    batch_b = ('batch',names['Bx'],1,rows_b)
    demand(not (names['Ax']|names['Bx']) & game.simple,'expected wide triggers')

    def task(probe):
        # Off the two illustrated paths, only correctness matters.
        if probe(names['Az'],1) or probe(names['Bz'],1):
            return game.direct(probe)
        game.reply(batch_a,probe)
        game.reply(batch_b,probe)
        if probe(names['A1'],1) and probe(names['Ab1'],1):
            return 1
        return game.direct(probe)

    plan = guards.explicit(task,9,Counter())
    counts = guards.profile(plan)
    demand(sum(c << (9-d) for (_,d),c in counts.items()) == 512,'profile')
    seen = []
    for early in ('A','B'):
        late = 'B' if early=='A' else 'A'
        x = sum(names[n] for n in ['Ax','Bx','A1','B1','Ab1',late+'0'])
        log,cache = [],{}
        def read(i,guess):
            if i not in cache:
                log.append(rev[i])
                cache[i] = int(bool(i&x))
            return cache[i]

        state = game.start
        for test in [('bit',names['Az'],1),('bit',names['Bz'],1),batch_a,batch_b]:
            reply = game.reply(test,read)
            if test[0]=='bit':
                state = game.advance(state,test[1],0)
            else:
                options = game.trigger(state,*test[1:])
                state = next(s for k,_,s in options if k==reply)
            if state.level:
                demand(game.scan(state) is None,'unexpected scan')
                state = game.release(state)
        seen.append(state)
        demand(len(log)==8 and state.earned==4,'history length')
        read(names['A1'],1)
        demand(len(log)==8+(early=='A'),'cache difference')
        read(names['Ab1'],1)
        demand(task(read)==1 and any(v&x==v for v in rows),'truth')
        node = plan.root
        raw = []
        while isinstance(node,ss.Action):
            raw.append(rev[node.source])
            node = node.right if x & node.source else node.left
        demand(raw==log[:9] and node==(None if early=='A' else 1),'actual interruption')
        emit(width=width,original=exact,first=early,raw=raw,
             bits=len(slots),terms=len(rows),queries_until_one=len(log),
             state_rows=len(state.rows),credit=state.earned,
             depth=9,answer=node,patterns=len(counts))
    demand(seen[0]==seen[1],'different virtual states')


def pin():
    # A confirmed P part stays fixed after a C answer kills its row.
    from types import SimpleNamespace
    positions = [1,2,4,8,16,32,64,128,256,512]
    slots = {i:ss.direct(((i,None),)) for i in positions[:3]}
    extra = {8:ss.direct(((8,1),(16,None))),32:ss.direct(((32,1),(64,None)))}
    slots.update(extra)
    slots[128] = SimpleNamespace(fee=32,chain=())
    slots[256] = SimpleNamespace(fee=32,chain=())
    slots[512] = SimpleNamespace(fee=32,chain=())
    game = bounded.Game((11,37,1|128,2|256,8|512),slots,1,16,16,8,4,ratio=1)
    start = game.start._replace(level=16)
    test, options = game.scan(start)
    demand(test[:3]==('scan',(1,2),(8,)),'wrong row')
    after = next(p for i,_,p in options if i==8)
    demand(after.ones==3 and 11 not in after.rows and 37 in after.rows,'lost confirmation')
    remaining = game.release(after)
    demand(36 in remaining.rows and not any(v&3 for v in remaining.rows),'resurrected literal')
    emit(row=11,confirmed=after.ones,zero=8,original=37,remaining=remaining.rows)


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('mode',choices=('cache','confirmed'))
    if cli.parse_args().mode=='cache':
        history(4)
        history(bounded.width_limit(2))
    else:
        pin()
