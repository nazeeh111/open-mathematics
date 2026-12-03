"""Interval products from the seven weight-13 pairs in Craigen et al., Table 3."""
from collections import defaultdict
from itertools import product
import json

SEEDS = (
    ('10-1-0011','100---1--'),
    ('1000-000101','1110-110-1-'),
    ('100-0-10010011','110-100001000-'),
    ('101-00010-01001','10100--00-0000-'),
    ('1001010-110-0-001','1000000010100000-'),
    ('10100000-0001010-01','100000110001-00000-'),
    ('1000-00000101010-01','110000100000-00001-'),
)


def signed_rows(seed):
    rows = tuple(tuple({'1':1, '-':-1, '0':0}[letter] for letter in row) for row in seed)
    length = len(rows[0])
    if any(len(row)!=length or not row[0] or not row[-1] for row in rows):
        raise ValueError('invalid endpoint')
    norm = [sum(row[i]*row[i+k] for row in rows for i in range(length-k)) for k in range(length)]
    if norm != [13]+[0]*(length-1):
        raise ValueError('invalid weight-13 seed')
    return rows


def orientations(seed):
    rows=signed_rows(seed)
    supports=[frozenset(i for i,x in enumerate(row) if x) for row in rows]
    d=len(seed[0])-1
    for swap,rev_a,rev_b in product(range(2),repeat=3):
        a,b=supports[swap],supports[1-swap]
        if rev_a:a=frozenset(d-v for v in a)
        if rev_b:b=frozenset(d-v for v in b)
        yield (swap,rev_a,rev_b),a,b


def base_edges(a,b):
    d=max(a)
    ar={d-i for i in a}
    br={d-i for i in b}
    # The state gives all starts in the previous d positions (age, kind).
    states=[()]
    index={():0}
    edges=[]
    for u,history in enumerate(states):
        for kind in (0,1,2):
            entries=history+(((0,kind),) if kind else ())
            h=sum(age in (a if side==1 else br) for age,side in entries)
            g=sum(age in (b if side==1 else ar) for age,side in entries)
            if h>1 or g>1:continue
            nxt=tuple((age+1,side) for age,side in entries if age<d)
            if nxt not in index:
                index[nxt]=len(states)
                states.append(nxt)
            edges.append((u,index[nxt],h,1-g,(kind,)))
    return edges


def cyclic(edges):
    """Keep precisely the edges belonging to a directed cycle (Kosaraju)."""
    out=defaultdict(list)
    back=defaultdict(list)
    for u,v,*_ in edges:
        out[u].append(v)
        back[v].append(u)
    order=[]
    seen=set()
    for start in list(out):
        if start in seen:continue
        seen.add(start)
        stack=[(start,iter(out[start]))]
        while stack:
            node,neighbors=stack[-1]
            nxt=next(neighbors,None)
            if nxt is None:
                order.append(node)
                stack.pop()
            elif nxt not in seen:
                seen.add(nxt)
                stack.append((nxt,iter(out[nxt])))
    component={}
    for start in reversed(order):
        if start in component:continue
        component[start]=start
        todo=[start]
        for node in todo:
            for old in back[node]:
                if old not in component:
                    component[old]=start
                    todo.append(old)
    return [edge for edge in edges if component[edge[0]]==component[edge[1]]]


def pair_graph(left,right):
    return [((u,x),(v,y),h,f,actions+more,i,j)
            for i,(u,v,h,match,actions) in enumerate(left)
            for j,(x,y,want,f,more) in enumerate(right) if match==want]


def channel_cycles(a,b):
    base=base_edges(a,b)
    while base:
        pairs=cyclic(pair_graph(base,base))
        kept={e[5] for e in pairs}&{e[6] for e in pairs}
        if len(kept)==len(base):break
        base=[e for j,e in enumerate(base) if j in kept]
    if not base:return []
    pairs=[e[:5] for e in cyclic(pair_graph(base,base))]
    return [e[:5] for e in cyclic(pair_graph(pairs,base))]


def inspect_cycles(edges):
    forward={u:(v,actions) for u,v,_,_,actions in edges}
    if len(forward)!=len(edges) or len({v for v,_ in forward.values()})!=len(edges):
        raise ValueError('cyclic graph is not a union of disjoint simple cycles')
    steps={}
    seen=set()
    for start in forward:
        if start in seen:continue
        node=start
        letters=[]
        while node not in seen:
            seen.add(node)
            node,acts=forward[node]
            letters.append(acts)
        if node!=start or len(letters)!=26:
            raise ValueError('unexpected period')
        xs=[]; ys=[]
        for channel in zip(*letters):
            if channel.count(1)!=1 or channel.count(2)!=1:
                raise ValueError('unexpected tile-start multiplicity')
            xs.append(channel.index(1))
            ys.append(channel.index(2))
        offsets={(y-x)%26 for x,y in zip(xs,ys)}
        increments={(b-a)%26 for a,b in zip(xs,xs[1:])}
        if len(offsets)!=1 or len(increments)!=1:
            raise ValueError('incompatible phases')
        gap,step=offsets.pop(),increments.pop()
        if steps.setdefault(gap,step)!=step:
            raise ValueError('phase type does not determine next start')
    return steps


def unary(a,b):
    # The period argument in the proof gives s a multiple of g and d+s/g<26.
    d=max(a)
    out=[]
    for shift in range(1,26-d):
        near=a|{shift+j for j in b}
        if len(near)!=13:continue
        far={d+shift-j for j in near}
        for x,y in product(range(26-d-shift),repeat=2):
            if {x+j for j in near}|{y+j for j in far}==set(range(26)):
                out.append((shift,x,y))
    if len(out)!=1:
        raise ValueError('unexpected unary tiling choices')
    return out[0]


def interval_control(seed, orientation, tile):
    swap,ra,rb=orientation
    first,second=signed_rows(seed)[::(-1 if swap else 1)]
    if ra:first=first[::-1]
    if rb:second=second[::-1]
    shift,x,y=tile
    length=len(first)+shift
    u=[0]*length
    v=[0]*length
    for j,value in enumerate(first):
        u[j]=v[j]=value
    for j,value in enumerate(second):
        u[j+shift]+=value
        v[j+shift]-=value
    left=[0]*26
    right=[0]*26
    for j in range(length):
        left[x+j]+=u[j]
        right[x+j]+=v[j]
        left[y+j]-=v[length-1-j]
        right[y+j]+=u[length-1-j]
    if set(left+right)!={-1,1}:
        raise ValueError('nonbinary length-26 control')
    for k in range(1,26):
        if sum(left[i]*left[i+k]+right[i]*right[i+k] for i in range(26-k)):
            raise ValueError('nonzero aperiodic correlation')
    return [''.join('+' if x==1 else '-' for x in row) for row in (left,right)]


def main():
    report=[]
    for i,seed in enumerate(SEEDS):
        cases=[]
        for orientation,a,b in orientations(seed):
            edges=channel_cycles(a,b)
            case={'orientation':orientation,'cyclic_edges':len(edges)}
            if edges:
                if i!=1 or max(a)!=10:
                    raise ValueError('unexpected surviving seed')
                tile=unary(a,b)
                case.update(phases=inspect_cycles(edges),tile=tile,
                            control_26=interval_control(seed,orientation,tile))
            cases.append(case)
        report.append({'seed':i+1,'source_length':len(seed[0]),'orientations':cases})
    print(json.dumps(report,sort_keys=True,indent=2))


if __name__=='__main__': main()
