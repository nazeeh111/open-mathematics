"""Check the five-color port templates and the mixed matched-pair exceptions."""
from itertools import permutations
from pilot import accepts_constraints, direct_accepts, named_constraints
from petersen_pole import EDGES as P
from heawood_pole import EDGES as H

K = [(j,v) for j in range(3) for v in (5+j,3,4)]
SHAPES = {'K':K,'P':P,'H':H}
KW = '014120132'
HW = '014120132243101043432'
P_MIXED = '012102132034134'
P_PAIRED = '023120123134014'


def profiles(shape, word):
    edges = SHAPES[shape]
    colors = tuple(map(int,word))
    assert len(colors)==len(edges) and set(colors)<=set(range(5))
    assert accepts_constraints(named_constraints(edges),colors) and direct_accepts(edges,colors)
    states = []
    for j in range(3):
        p = colors[3*j]
        state = [0]*5
        for i in (3*j+1,3*j+2):
            u = edges[i][1]
            state[colors[i]] = 1+any(p==c and u in e for e,c in zip(edges,colors))
        states.append(tuple(state))
    return states


def fits(a,b):
    return all(x+y<=2 for x,y in zip(a,b,strict=True))


def replace_by_h(word):
    """Find a Heawood template bounded by the given K2,3 port profiles."""
    limit = profiles('K',word)
    base = profiles('H',HW)
    for xyz in permutations((2,3,4)):
        perm = (0,1,*xyz)
        for order in ((0,1,2),(0,2,1)):
            result = []
            for j in order:
                state = [0]*5
                for c,length in enumerate(base[j]):
                    state[perm[c]] = length
                result.append(tuple(state))
            if all(a<=b for s,t in zip(result,limit) for a,b in zip(s,t)):
                return result
    raise AssertionError('no Heawood substitution')


def hub_word(top,bottom):
    return ''.join(str(x) for i,p in enumerate((0,1,1)) for x in (p,int(top[i]),int(bottom[i])))


def replay():
    k = profiles('K',KW)
    h = profiles('H',HW)
    assert k==[(0,1,0,0,2),(1,0,2,0,0),(0,0,1,2,0)]
    assert all(x<=y for s,t in zip(h,k) for x,y in zip(s,t))
    paired = profiles('P',P_PAIRED)
    mixed = profiles('P',P_MIXED)
    assert paired[0]==(0,0,1,1,0)
    assert mixed[0][1]==1 and {i for i,d in enumerate(mixed[0]) if d}=={1,2}
    for states in (h,k,paired,mixed):
        assert {i for i,d in enumerate(states[1]) if d}=={0,2}
        assert {i for i,d in enumerate(states[2]) if d}=={2,3}
    # Mixed parallel pair in order (minority, incoming, outgoing).
    p = profiles('P','013134123024024')
    special = '012143130'
    kpair = profiles('K',special)
    assert fits(p[0],kpair[0]) and fits(p[2],kpair[1])
    assert {i for i,d in enumerate(p[1]) if d}=={3,4}
    assert {i for i,d in enumerate(kpair[2]) if d}=={0,3}
    replace_by_h(special)
    # The triple bond has no external cyclic port.
    pk = hub_word('132','403')
    assert all(fits(s,t) for s,t in zip(profiles('K',pk),profiles('P','012120130234134')))
    replace_by_h(pk)
    # The remaining exceptional skeleton has only K/H blocks.
    order = [(1,2,3),(0,2,3),(3,0,1),(2,0,1)]
    rows = [('402','123'),('340','124'),('204','143'),('320','142')]
    states = []
    for a,b in rows:
        word = hub_word(a,b)
        states.append(profiles('K',word))
        replace_by_h(word)
    for v,ns in enumerate(order):
        for i,w in enumerate(ns):
            j = order[w].index(v)
            assert (i==0)==(j==0) and fits(states[v][i],states[w][j])
    print('Regular templates, composite parallel pair, triple bond and K4 verified.')


if __name__=='__main__':
    replay()
