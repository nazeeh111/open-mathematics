"""Exact orientation totals of an integer row profile in binary run lengths.

interval(a,b,runs) uses (length, occupied width) pairs in bottom-up order.
A first-label rectangle has width b and height a, a second-label rectangle
width a and height b. The side order is preserved. The row constraints
alone do not test whether a two-dimensional placement exists.

All work is on run boundaries, arithmetic progressions and a transportation
network. Neither a wall length nor a flow value bounds a counting loop.
"""
from dataclasses import dataclass
from math import gcd


@dataclass(frozen=True)
class _Route:
    start: int
    first: int
    second: int
    amount: int


def _transport(nodes, links, cost_index, height):
    """Optimal integer transport by scaling balances from the top bit.

    Each link (u,v,i,j) represents the path of i steps of length a
    and j steps of length b. Minimize either i or j per unit of flow.
    The extra vertex temporarily absorbs any unmatched binary digits.
    """
    if not nodes:
        return ()
    if not links:
        return None
    if len(nodes)==2:
        u,v,i,j = links[0]
        return (_Route(nodes[u][0],i,j,nodes[u][1]),)

    hub = len(nodes)
    n = hub+1
    supply = sum(d for _,d in nodes if d>0)
    penalty = height*supply+1
    graph = [[] for _ in range(n)]
    amounts = []

    def add(u,v,cost):
        edge = len(amounts)
        amounts.append(0)
        graph[u].append((v,cost,edge,1))
        graph[v].append((u,-cost,edge,-1))

    for link in links:
        add(link[0],link[1],link[cost_index])
    for u in range(hub):
        add(u,hub,penalty)
        add(hub,u,penalty)

    potential = [0]*n

    def augment(source,sink):
        # Reduced costs are nonnegative on the residual graph. Compute
        # all distances, including vertices beyond the desired sink.
        dist = [None]*n
        parent = [None]*n
        visited = [False]*n
        dist[source] = 0
        for _ in range(n):
            du,u = min((d,i) for i,d in enumerate(dist)
                       if d is not None and not visited[i])
            visited[u] = True
            for v,cost,edge,step in graph[u]:
                if step<0 and not amounts[edge]:
                    continue
                reduced = cost+potential[u]-potential[v]
                if reduced < 0:
                    raise ArithmeticError("negative reduced cost")
                if dist[v] is None or dist[v]>du+reduced:
                    dist[v] = du+reduced
                    parent[v] = u,edge,step
        for i,d in enumerate(dist):
            potential[i] += d
        while sink != source:
            sink,edge,step = parent[sink]
            amounts[edge] += step

    for bit in range(max(abs(d).bit_length() for _,d in nodes)-1,-1,-1):
        amounts[:] = [2*f for f in amounts]
        for u,(_,d) in enumerate(nodes):
            if (abs(d)>>bit)&1:
                if d>0:
                    augment(u,hub)
                else:
                    augment(hub,u)
    if any(amounts[len(links):]):
        return None

    paths = []
    check = [d for _,d in nodes]
    for link,f in zip(links,amounts):
        u,v,i,j = link
        reduced = link[cost_index]+potential[u]-potential[v]
        if reduced<0 or (f and reduced) or f<0:
            raise ArithmeticError("transport optimality check failed")
        if f:
            paths.append(_Route(nodes[u][0],i,j,f))
            check[u] -= f
            check[v] += f
    if any(check):
        raise ArithmeticError("transport does not balance")
    return tuple(paths)


def _pair(D,g,A,B,inv_a):
    """Two extreme step counts for an exact path of length D."""
    if D<=0 or D%g:
        return None
    target = D//g
    i = (target*inv_a)%B
    if i*A>target:
        return None
    j = (target-i*A)//B
    q = j//A
    return (i,j),(i+q*B,j-q*A)


@dataclass(frozen=True)
class Profile:
    """An attainable count progression and indexed profiles for its members."""
    a: int
    b: int
    height: int
    total: int
    first: int
    last: int
    step: int
    _events: tuple
    _low: tuple
    _high: tuple
    _rooms: tuple

    def __contains__(self,k):
        return type(k) is int and self.first<=k<=self.last and (k-self.first)%self.step==0

    def starts(self,k,y):
        """Pair of first- and second-label starts at an integer row index.

        Across queries at the same k the answers describe one consistent
        profile. Positions below zero and past the top have zero starts.
        """
        if k not in self or type(y) is not int:
            raise ValueError("expected an attainable count and an integer row")
        if not 0<=y<self.height:
            return 0,0
        a,b = self.a,self.b
        g = gcd(a,b)
        A,B = a//g,b//g
        inv = pow(A,-1,B)
        residue = y%g
        c = sum(dr for t,dr,ds in self._events if t<=y and (y-t)%a==0)
        d = sum(ds for t,dr,ds in self._events if t<=y and (y-t)%b==0)
        for path in self._low:
            z = y-path.start
            if 0<=z<path.first*a and z%a==0:
                c += A*path.amount
            z -= path.first*a
            if 0<=z<path.second*b and z%b==0:
                d += B*path.amount

        # Greedily apportion the requested increase over the active
        # residue classes modulo g, always in the same order.
        left = (k-self.first)//self.step
        take = 0
        for t,room in self._rooms:
            if t==residue:
                take = min(left,room)
                break
            left = max(0,left-room)
        if not take:
            return c,d

        def clipped(level):
            # Count the first-step starts on each route at or below
            # level, restricted to the residue of level modulo b.
            value = 0
            for sign,paths in ((1,self._high),(-1,self._low)):
                for path in paths:
                    delta = level-path.start
                    if delta<0 or delta%g:
                        continue
                    begin = (delta//g*inv)%B
                    end = min(delta//a,path.first-1)
                    if begin<=end:
                        value += sign*path.amount*(1+(end-begin)//B)
            return max(0,min(value,take))

        t = clipped(y)
        return c+A*(t-clipped(y-b)),d+B*(clipped(y-a)-t)


def _changes(runs):
    height = before = area = 0
    changes = []
    for entry in runs:
        if (type(entry) not in (tuple,list) or len(entry)!=2
                or any(type(x) is not int for x in entry)
                or entry[0]<=0 or entry[1]<0):
            raise ValueError("each run needs positive length and nonnegative width")
        length,width = entry
        if width != before:
            changes.append((height,width-before))
        height += length
        area += length*width
        before = width
    if before:
        changes.append((height,-before))
    return height,area,changes


def interval(a,b,runs):
    """Return a Profile, or None if the integer row equations are infeasible."""
    if any(type(d) is not int or d<=0 for d in (a,b)):
        raise ValueError("expected positive tile lengths")
    H,area,changes = _changes(runs)
    if area%(a*b):
        return None
    g = gcd(a,b)
    A,B = a//g,b//g
    inv_a,inv_b = pow(A,-1,B),pow(B,-1,A)
    r,s = {},{}
    nodes,events = [],[]
    for y,jump in changes:
        if jump%g:
            return None
        f = jump//g
        prev = r.get(y%a,0)
        r[y%a] = (prev+inv_b*f)%A
        dr = r[y%a]-prev
        prev = s.get(y%b,0)
        s[y%b] = (prev+inv_a*f)%B
        ds = s[y%b]-prev
        events.append((y,dr,ds))
        supply,rem = divmod(f-B*dr-A*ds,A*B)
        if rem:
            raise ArithmeticError("inconsistent jump residues")
        if supply:
            nodes.append((y,supply))
    if any(r.values()) or any(s.values()):
        return None
    if sum(m for _,m in nodes):
        raise ArithmeticError("unbalanced event supplies")

    short,long = [],[]
    for i,(start,f) in enumerate(nodes):
        if f<=0:
            continue
        for j,(end,d) in enumerate(nodes):
            if d>=0:
                continue
            extremes = _pair(end-start,g,A,B,inv_a)
            if extremes is not None:
                short.append((i,j,*extremes[0]))
                long.append((i,j,*extremes[1]))
    low = _transport(nodes,short,2,H)
    if low is None:
        return None
    high = _transport(nodes,long,3,H)
    if high is None:
        raise ArithmeticError("transport optima disagree on feasibility")

    baseline,rem = divmod(-sum(y*dr for y,dr,_ in events),a)
    if rem:
        raise ArithmeticError("nonintegral residue total")
    first = baseline+A*sum(p.first*p.amount for p in low)
    last = baseline+A*sum(p.first*p.amount for p in high)
    room = {}
    for sign,paths in ((1,high),(-1,low)):
        for path in paths:
            t = path.start%g
            room[t] = room.get(t,0)+sign*path.amount*path.first
    if any(v<0 or v%B for v in room.values()):
        raise ArithmeticError("inconsistent residue-class endpoints")
    rooms = tuple((t,v//B) for t,v in sorted(room.items()) if v)
    return Profile(a,b,H,area//(a*b),first,last,A*B,tuple(events),low,high,rooms)
