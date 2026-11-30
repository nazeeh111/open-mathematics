"""Check whether two labeled extra rows can impose max crease width 2 on five stamps."""
from betweenness import orders as constrained_orders
from strip_join import hinges, orders, signature


def max_width(order):
    rank = {v:i for i,v in enumerate(order)}
    return max(abs(rank[a]-rank[a+1])-1 for a in range(len(order)-1))


def compatible_labels(row, order):
    """All MV labelings (encoded by hinge directions) that admit this row order."""
    n = len(order)
    edges = list(hinges(3,n))
    row_order = [v+row*n for v in order]
    comparisons = list(zip(row_order,row_order[1:]))
    return {signature(o,edges) for o in constrained_orders(n,comparisons)}


def check():
    n = 5
    signs = (False,True,True,False)
    families = sorted(o for o in orders(1,n) if signature(o,hinges(1,n))==signs)
    yes = [o for o in families if max_width(o)<=2]
    no = [o for o in families if max_width(o)>2]
    assert len(yes)==len(no)==2
    for o in families:
        print('row order',o,'max width',max_width(o))
    for row in range(3):
        a,b = [compatible_labels(row,o) for o in yes]
        c,d = [compatible_labels(row,o) for o in no]
        candidates = a & b
        assert candidates and candidates <= c|d
        print(f'row {row}: {len(candidates)} labelings retain both desired orders; '
              f'{len(candidates-(c|d))} exclude both violating orders; '
              f'{len(candidates & c & d)} admit both violating orders',flush=True)


if __name__=='__main__':
    check()
