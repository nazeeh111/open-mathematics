"""Check the staircase side contacts and all triangle-to-triangle order constraints."""
from itertools import combinations, permutations

corners = frozenset(range(3))
sides = [frozenset(e) for e in combinations(corners,2)]


def cells(order):
    i,j,k = order
    return [frozenset(t) for t in [(i,j,k,k+3), (i,j,j+3,k+3), (i,i+3,j+3,k+3)]]


def contact(order,side,kind):
    u,w = sorted(side,key=order.index)
    face = {u,w,w+3} if kind=='B' else {u,u+3,w+3}
    return face <= cells(order)[0 if kind=='B' else 2]


def main():
    orders = list(permutations(corners))
    for order in orders:
        bs,ms,ts = cells(order)
        assert len(bs&ms)==len(ms&ts)==3 and len(bs&ts)==2
        for side in sides:
            u,w = sorted(side,key=order.index)
            quad = {u,w,u+3,w+3}
            faces = {t&quad for t in (bs,ms,ts) if len(t&quad)==3}
            assert faces=={frozenset([u,w,w+3]),frozenset([u,u+3,w+3])}
            assert contact(order,side,'B') == (order[-1] in side)
            assert contact(order,side,'A') == (order[0] in side)
    internal = terminal = 0
    for incoming in sides:
        for first,second in permutations(incoming):
            allowed = [o for o in orders if o.index(first)<o.index(second)]
            for kind,other in [('B','A'),('A','B')]:
                assert any(contact(o,incoming,kind) for o in allowed)
                terminal += 1
                for outgoing in sides:
                    if outgoing == incoming:
                        continue
                    chosen = [o for o in allowed
                              if contact(o,incoming,kind) and contact(o,outgoing,other)]
                    assert chosen
                    internal += 1
    print(f'All 6 staircase orders, {internal} propagation cases and {terminal} terminal cases verified.')


if __name__=='__main__':
    main()
