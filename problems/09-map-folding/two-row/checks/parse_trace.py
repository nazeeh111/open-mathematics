"""Recover the gap schedule of a successful Boolean interval parse.

Each entry in the schedule is an atomic operation on a chain of gaps.
The two copies of one junction and the partners of a matched ray must
be executed together. We use a topological order instead of explicitly
assigning real widths. Strict feasibility follows from the time lemma.
"""
from collections import defaultdict
from graphlib import TopologicalSorter

TOP, BOTTOM = -1, -2


def require(condition, message):
    if not condition:
        raise ValueError(message)


def events(word, analysis):
    """Yield (word points, gaps removed, gaps created) in sweep order."""
    (start, stop), (w, a, b, u, f, height, charge) = analysis
    m = len(w)
    perimeter = m//2
    representative = list(range(len(word)+2))
    edges = []
    tasks = []
    used = set()

    def point(pos):
        i = pos % perimeter
        return min(i, perimeter-i)

    def column(slot):
        i = (slot-1) % perimeter
        return min(i, perimeter-1-i)

    def root(i):
        while representative[i]!=i:
            representative[i] = representative[representative[i]]
            i = representative[i]
        return i

    def pair(i,j):
        x,y = root(point(i)),root(point(j))
        require(x!=y, 'a match closed a cycle')
        representative[x]=y

    def gap(i,j,x,y,s):
        edges.append((point(i),point(j),(x,y,s)))

    def take(pos):
        require(start<=pos<start+perimeter and pos not in used,
                'boundary symbol consumed twice')
        used.add(pos)
        return pos

    def pieces(i,end,floor):
        # A piece can be a marker or one cap and its outside R.
        table = f if floor else u
        if w[i] in 'NS' and table[i+1][end]:
            return i+1,i,None
        for k in range(i+2,end+1):
            if not table[k][end]:
                continue
            if w[k-1]=='R':
                if floor and charge[i]==charge[k-1] and b[m-k+1][m-i]:
                    return k,k-1,(i,k-1,False)
                if not floor and a[i][k-1]:
                    return k,k-1,(i,k-1,True)
            if w[i]=='R':
                if floor and charge[i+1]==charge[k] and a[i+1][k]:
                    return k,i,(i+1,k,True)
                if not floor and b[m-k][m-i-1]:
                    return k,i,(i+1,k,False)
        raise ValueError('missing first exterior piece')

    def exterior(i,end,floor):
        prev = i-1
        while True:
            if i==end:
                station = end
            else:
                k,station,cap = pieces(i,end,floor)
                take(station)
                if cap:
                    tasks.append((*cap,station))
            if floor:
                gap(station,prev,TOP,column(i),0)
            else:
                gap(prev,station,column(i),BOTTOM,0)
            if i==end:
                break
            i,prev = k,station

    take(start)
    take(stop)
    exterior(start+1,stop,False)
    exterior(stop+1,start+perimeter,True)
    reverse = w[::-1]

    def decompose(left,right,forward):
        # In the following local coordinates x is always read from
        # its positive slot. Convert each child to perimeter coordinates.
        if forward:
            s,tab,other,i,j = w,a,b,left,right
        else:
            s,tab,other,i,j = reverse,b,a,m-right,m-left

        def empty_net(k,l):
            if forward:
                return charge[k]==charge[l]
            return charge[m-l]==charge[m-k]

        def atom(pos):
            return take(pos if forward else m-pos-1)

        def child(i,j,keep=True):
            x,y = (i,j) if forward else (m-j,m-i)
            return x,y,forward==keep

        require(tab[i][j] and forward==(height[left]%2==1), 'cap sign error')
        if j==i+1:
            require(s[i]=='C', 'nonconvex leaf')
            return atom(i), []
        if s[j-1] in 'NS':
            if tab[i][j-1]:
                return atom(j-1), [child(i,j-1)]
            if empty_net(i,j) and s[i]==s[j-1] and tab[i+1][j-1]:
                x,y=atom(i),atom(j-1)
                pair(x,y)
                return x, [child(i+1,j-1)]
        for k in range(i+1,j-1):
            if s[k]=='R' and tab[i][k] and tab[k+1][j] and empty_net(k+1,j):
                return atom(k), [child(i,k),child(k+1,j)]
            if (s[j-1]=='R' and tab[i][k] and other[m-j+1][m-k]
                    and empty_net(k,j-1)):
                return atom(j-1), [child(i,k),child(k,j-1,False)]
            if s[i]=='R' and empty_net(i,j) and tab[k+1][j] and other[m-k-1][m-i-1]:
                return atom(i), [child(i+1,k+1,False),child(k+1,j)]
        raise ValueError('missing bounded cap')

    while tasks:
        left,right,forward,parent = tasks.pop()
        station,children = decompose(left,right,forward)
        s = charge[right]-charge[left]
        if forward:
            gap(parent,station,column(left),column(right),-s)
        else:
            gap(station,parent,column(right),column(left),s)
        tasks.extend((*child,station) for child in children)
    require(len(used)==perimeter, 'incomplete boundary parse')

    incoming, outgoing = defaultdict(list), defaultdict(list)
    schedule = TopologicalSorter()
    groups = defaultdict(list)
    for pt in range(len(word)+2):
        groups[root(pt)].append(pt)
        schedule.add(root(pt))
    for x,y,data in edges:
        x,y = root(x),root(y)
        require(x!=y, 'self incident gap')
        schedule.add(y,x)
        outgoing[x].append(data)
        incoming[y].append(data)
    incoming[root(point(start))].append((TOP,BOTTOM,0))
    outgoing[root(point(stop))].append((TOP,BOTTOM,0))
    for r in schedule.static_order():
        yield groups[r], incoming[r], outgoing[r]
