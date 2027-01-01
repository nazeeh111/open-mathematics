"""Construct and verify one physical stack for an accepted bit string.

This implementation follows the accessible-point proof in the article.
Integers in the final two rows are layer ranks, increasing from bottom
to top. A reserved point is a private object that is never a cell.
"""
import argparse
import json
from cubic import analyze, compass
from parse_trace import TOP, BOTTOM, events, require


def verify(bits, rows):
    """Independent raw-input test. Does not call the compass parser."""
    if not bits or len(bits)%3!=1 or set(bits)-{'0','1'} or len(rows)!=2:
        return False
    n = (len(bits)+2)//3
    if any(len(r)!=n for r in rows):
        return False
    ranks = [x for r in rows for x in r]
    if any(type(x) is not int for x in ranks) or sorted(ranks)!=list(range(2*n)):
        return False
    pages = [[None]*(2*n) for _ in range(3)]
    offset = 0
    for r in range(2):
        for c in range(n):
            for i,j,page in ((r,c+1,c%2),(r+1,c,2)):
                if i>=2 or j>=n:
                    continue
                x,y = rows[r][c],rows[i][j]
                if (x<y)!=((r+c)%2==int(bits[offset])):
                    return False
                offset+=1
                pages[page][x],pages[page][y] = y,x
    for row in pages:
        pending = []
        for i,mate in enumerate(row):
            if mate is None:
                continue
            if i<mate:
                pending.append(mate)
            elif not pending or pending.pop()!=i:
                return False
        if pending:
            return False
    return offset==len(bits)


def path(gaps):
    start = {a:(b,s) for a,b,s in gaps}
    left = set(start)-{b for a,b,s in gaps}
    require(len(left)==1 and len(start)==len(gaps), 'gaps do not form a path')
    chain = [left.pop()]
    values = []
    while chain[-1] in start:
        b,s=start.pop(chain[-1])
        chain.append(b)
        values.append(s)
    require(not start, 'disconnected gaps')
    return chain,values


def batch(columns):
    return [(c,0) for c in columns]+[(c,1) for c in reversed(columns)]


def high(page,weight):
    return (2*page-1)*weight==1


def construct(bits, log=None):
    word = compass(bits)
    if word is None:
        return None
    analysis = analyze(word)
    if analysis is None:
        return None
    n = len(word)+1
    order = []
    pages = {}
    active = [TOP,BOTTOM]
    # Each finite active gap owns a sequence of reserved places.
    reserve = {(TOP,BOTTOM):[]}
    values = {(TOP,BOTTOM):0}

    for points,remove,add in events(word,analysis):
        old,counters = path(remove)
        new,targets = path(add)
        a,b = old[0],old[-1]
        start = active.index(a)
        require((new[0],new[-1])==(a,b), 'operation changes the exterior')
        require(active[start:start+len(old)]==old, 'noncontiguous tile')
        for x,y,s in remove:
            require(values.pop((x,y))==s, 'incorrect counter on arrival')
        free = reserve[old[0],old[1]]
        for x,y,_ in remove:
            del reserve[x,y]
        here,there = old[1:-1],new[1:-1]
        require(all(x not in pages for x in there), 'column used twice')
        require(not any(counters[1:]) and not any(targets[1:]), 'internal gap not zero')
        require(len(free)==abs(counters[0]), 'missing reserve')
        if not here:
            # Birth. Just wrap the next inner column, or create an
            # empty slot and a fresh reserve if the gap is exposed.
            require(1<=len(there)<=2, 'invalid birth')
            action = 'insert'
            if b!=BOTTOM:
                page = pages[b]
                require(targets[0]==counters[0], 'lost counter at birth')
                for c in there:
                    order.insert(order.index((b,0)),(c,0))
                    order.insert(order.index((b,1))+1,(c,1))
            else:
                s = targets[0]
                page = (pages[a] if a!=TOP else 0) ^ (abs(s)%2)
                pos = order.index((a,0))+1 if a!=TOP else len(order)
                block = batch(there)
                free = []
                for t in range(abs(s)):
                    place=object()
                    free.append(place)
                    if high(page ^ (t%2), -1 if s>0 else 1):
                        block.append(place)
                    else:
                        block.insert(0,place)
                order[pos:pos] = block
        elif not there:
            require(1<=len(here)<=2, 'invalid death')
            action = 'remove'
            if b==BOTTOM:
                free=[]
        else:
            require(b==BOTTOM and len(here)==len(there), 'invalid ray suffix')
            require(all(pages[c]==pages[here[0]] for c in here), 'different outgoing pages')
            kinds = {word[pt-1] for pt in points}
            require(kinds in ({'N'},{'S'}), 'not a ray batch')
            action = kinds.pop()
            weight = 1 if action=='N' else -1
            page = 1-pages[here[0]]
            require(targets[0]==(0 if a==TOP else counters[0]+weight), 'bad visible sum')
            copy = batch(there)
            if len(free)>abs(targets[0]):
                pos = order.index(free[0])
                order[pos:pos+1] = copy
                free = free[1:]
            else:
                right = high(1-page,weight)
                pos = order.index((here[0],int(right))) + int(right)
                if a!=TOP:
                    place = object()
                    free = [place]+free
                    if right:
                        copy.append(place)
                    else:
                        copy.insert(0,place)
                order[pos:pos]=copy
        require(len(free)==abs(targets[0]), 'incorrect number of remaining points')
        for c in there:
            pages[c]=page
        for x,y,s in add:
            reserve[x,y] = free if x==a else []
            values[x,y] = s
        active[start:start+len(old)] = new
        if log is not None:
            log.append(dict(points=points,action=action,active=active[1:-1],
                            counters=[values[i,j] for i,j in zip(active,active[1:])]))

    require(active==[TOP,BOTTOM] and len(pages)==n, 'unfinished sweep')
    spine = [wall for wall in order if isinstance(wall,tuple)]
    require(len(spine)==len(set(spine))==2*n, 'duplicate wall')
    rows = [[0]*n for _ in range(2)]
    for rank,(c,wall) in enumerate(spine):
        rows[wall ^ pages[c]][c]=rank
    # Compare with the first seam only to calibrate global reflection.
    if (rows[0][0]<rows[1][0])!=(bits[int(n>1)]=='0'):
        rows = [[2*n-1-r for r in row] for row in rows]
    require(verify(bits,rows),'stack failed direct physical verification')
    return rows


if __name__=='__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('bits')
    cli.add_argument('--trace',action='store_true')
    args = cli.parse_args()
    log = [] if args.trace else None
    result = construct(args.bits,log)
    data = dict(input=args.bits, verdict='yes' if result else 'no', ranks=result)
    if log is not None:
        data['sweep']=log
    print(json.dumps(data,indent=2))
