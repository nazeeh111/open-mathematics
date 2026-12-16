"""Construct finite grid lists to audit the large-board proof on selected inputs.

Unlike large.large_decide or Plan.step this deliberately visits all the steps.
Even this replay never enumerates the tiles inside a grid. All coordinates are
on the normalized, landscape board. Indices in a path refer to syllables.
"""
from bisect import bisect_left, insort
from cyclic import Grid
from large import Plan, Step, inverse, x, y


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def dims(word):
    return (sum(z for k,z in word if not k), sum(z for k,z in word if k))


def realize(word,p):
    return [(k,2*p + z%p) for k,z in word]


def normalize(word,a,b):
    """Record reversible local replacements to the CRT free product normal form."""
    p = a*b
    w = [(k,r%p) for k,r in word]
    edits = []

    def edit(i,n,replacement):
        edits.append((i,w[i:i+n],replacement))
        w[i:i+n] = replacement

    # Skip unnecessary CRT splits. Move the a components to the left.
    ea = b*pow(b,-1,a)
    i = 0
    while i < len(w):
        k,r = w[i]
        if r==0:
            edit(i,1,[])
        elif r%a and r%b:
            edit(i,1,[(k,r*ea%p),(k,(1-ea)*r%p)])
            i += 2
        else:
            i += 1
    m = 0
    for j in range(len(w)):
        if w[j][1]%b == 0:
            for i in range(j-1,m-1,-1):
                edit(i,2,[w[i+1],w[i]])
            m += 1
    # Two independent reductions. Do the right one first to keep the split.
    for i,length in ((m,len(w)-m),(0,m)):
        j = 0
        while j < length:
            k,r = w[i+j]
            if r == 0:
                edit(i+j,1,[])
                length -= 1
            elif j > 0 and w[i+j-1][0] == k:
                edit(i+j-1,2,[(k,(w[i+j-1][1]+r)%p)])
                length -= 1
                j -= 1
            else:
                j += 1
    return w,edits


class Output:
    def __init__(self,plan):
        self.plan = plan
        self.grids = []
        self.holes = []
        self.turned = False

    def rectangle(self,x0,y0,w,h):
        if not w or not h:
            return
        a,b = self.plan.a,self.plan.b
        # Split strips in panel coordinates; reflect only completed grids.
        y_grid = self.plan.H-y0-h if self.turned else y0
        require(w>0 and h>0,"inverted rectangle")
        if w%a == 0 and h%b == 0:
            self.grids.append(Grid(x0,y_grid,a,b,w//a,h//b))
        elif w%b == 0 and h%a == 0:
            self.grids.append(Grid(x0,y_grid,b,a,w//b,h//a))
        elif w%(a*b) == 0 and h >= a*b:
            u = a*(h*pow(a,-1,b)%b)
            self.rectangle(x0,y0,w,u)
            self.rectangle(x0,y0+u,w,h-u)
        elif h%(a*b) == 0 and w >= a*b:
            u = a*(w*pow(a,-1,b)%b)
            self.rectangle(x0,y0,u,h)
            self.rectangle(x0+u,y0,w-u,h)
        else:
            raise ArithmeticError(("non-tileable filler",x0,y0,w,h))

    def frame(self,X,Y,c,d):
        p = self.plan.a*self.plan.b
        self.rectangle(X,Y,p+c,p)
        self.rectangle(X+p+c,Y,p,p+d)
        self.rectangle(X+p,Y+p+d,p+c,p)
        self.rectangle(X,Y+p,p,p+d)
        if c and d:
            y0 = self.plan.H-Y-p-d if self.turned else Y+p
            self.holes.append((X+p,y0,c,d))


class Sweep:
    """A path with spent north, unused east, active, unused north, spent east."""
    def __init__(self,out,X,Y,rx,ry,word):
        self.out = out
        self.a,self.b = out.plan.a,out.plan.b
        self.p = self.a*self.b
        require(rx%self.p == ry%self.p == 0 and min(rx,ry)>=0,"initial reserves")
        self.X,self.Y = X,Y
        self.path = [(1,0),(0,rx)] + realize(word,self.p) + [(1,ry),(0,0)]

    def origin(self,i):
        dx,dy = dims(self.path[:i])
        return self.X+dx,self.Y+dy

    def exchange(self,i):
        """Swap neighboring segments, tiling the forward sweep if perpendicular."""
        w = self.path
        (k,u),(l,v) = w[i:i+2]
        if k != l:
            require(k==0,"backward transfer of padding")
            self.out.rectangle(*self.origin(i),u,v)
        w[i],w[i+1] = w[i+1],w[i]

    def borrow(self,i,k,u):
        """Insert immediately before physical path index i."""
        if u == 0:
            return
        w = self.path
        at = len(w)-2 if k else 1
        left = w[at][1]-u
        require(u>0 and left>=0 and u%self.p==0,"insufficient padding")
        w[at] = (k,left)
        if k:
            w.insert(at,(k,u))
            for j in range(at-1,i-1,-1):
                self.exchange(j)
        else:
            w.insert(2,(k,u))
            for j in range(2,i):
                self.exchange(j)

    def release(self,i):
        w = self.path
        k,u = w[i]
        require(2<=i<len(w)-2 and u%self.p==0,"invalid release")
        if k:
            for j in range(i-1,0,-1):
                self.exchange(j)
            w.pop(1)
            w[0] = (1,w[0][1]+u)
        else:
            for j in range(i,len(w)-2):
                self.exchange(j)
            w.pop(-2)
            w[-1] = (0,w[-1][1]+u)

    def trim(self,keep_x=0,keep_y=0):
        for k,keep in ((0,keep_x),(1,keep_y)):
            delta = self.path[-2 if k else 1][1]-keep
            if delta:
                i = len(self.path)-2 if k else 2
                self.borrow(i,k,delta)
                self.release(i)

    def reverse(self,i):
        """A backward free commutation via seven forward cells."""
        w = self.path
        (_,v),(_,u) = w[i:i+2]
        P = 3*self.p
        self.borrow(i,0,P)
        self.borrow(i+3,1,P)
        X,Y = self.origin(i)
        # Bottom row spans the first two columns, the middle all three,
        # and the top row the last two.
        for dx,wx,lo,hi in ((0,u,0,P),(u,P-u,0,P+v),(P,u,v,P+v)):
            self.out.rectangle(X+dx,Y+lo,wx,hi-lo)
        w[i:i+4] = [(1,P),(0,u),(1,v),(0,P)]
        self.release(i+3)
        self.release(i)

    def rewrite(self,source,dest):
        f,forward = normalize(source,self.a,self.b)
        g,backward = normalize(dest,self.a,self.b)
        require(f==g,"unequal words")
        for j,old,new in forward + [(j,b,a) for j,a,b in reversed(backward)]:
            i = j+2
            before = realize(old,self.p)
            after = realize(new,self.p)
            w = self.path
            require(w[i:i+len(old)] == before,"rewrite position")
            if len(old)==2 and old[0][0]!=old[1][0]:
                if old[0][0] == 0:
                    self.exchange(i)
                else:
                    self.reverse(i)
            else:
                k = (before or after)[0][0]
                delta = dims(after)[k]-dims(before)[k]
                if delta > 0:
                    self.borrow(i,k,delta)
                w[i:i+len(old)+int(delta>0)] = after
                if delta < 0:
                    w.insert(i,(k,-delta))
                    self.release(i)
        require(self.path[2:-2] == realize(dest,self.p),"incorrect rewrite")

    def step(self,t):
        plan = self.out.plan
        require(t.valid(self.a,self.b,getattr(plan,"state_limit",40),
                        getattr(plan,"conjugator_limit",100)),"invalid step")
        if t.c == 0:
            if t.before != t.after:
                self.rewrite(t.before,t.after)
            return
        prefix = t.g+x(t.c)+y(t.d)
        tail = inverse(prefix)+t.before
        # Insert the word and its inverse from the outside in.
        for i,(k,z) in enumerate(prefix,2):
            pair = realize(((k,z),(k,-z)),self.p)
            self.borrow(i,k,sum(u for _,u in pair))
            self.path[i:i+1] = pair
        i = 2+len(t.g)
        if hasattr(t,"local"):
            require(t.local.residues==(t.c,t.d),"incompatible local packing")
            t.local.draw(self.out,*self.origin(i))
        else:
            self.out.frame(*self.origin(i),t.c,t.d)
        w = self.path
        w[i],w[i+1] = w[i+1],w[i]
        self.rewrite(t.g+y(t.d)+x(t.c)+tail,t.after)

    def inverse_pair(self,word):
        i = len(self.path)-2
        for k,z in reversed(word):
            pair = realize(((k,-z),(k,z)),self.p)
            self.borrow(i,k,sum(u for _,u in pair))
            self.path[i:i+1] = pair
            i += 1

    def cancel(self,i,word):
        n = len(word)
        require(self.path[i:i+2*n]==realize(word+inverse(word),self.p),"pair mismatch")
        for j in range(i+n-1,i-1,-1):
            (k,u),(l,v) = self.path[j:j+2]
            require(k==l,"axis mismatch")
            self.path[j:j+2] = [(k,u+v)]
            self.release(j)


def panel(out,X,width,steps,l):
    """Fill one panel, preserving the final state for the turn."""
    p = out.plan.a*out.plan.b
    packet = getattr(out.plan,"packet",10**8)*p
    first = steps[0].before
    last = steps[-1].after
    sw,sh = dims(realize(first,p))
    pad = 3*getattr(out.plan,"state_limit",40)+1
    wx,hy = pad*p + sw%p,pad*p + sh%p
    s = Sweep(out,X,0,width,out.plan.H-sh,first)
    work = steps + [Step(last,last,(),0,0)]*(l*l-len(steps))
    words = [work[j*l].before for j in range(l)]
    separators = [inverse(w) for w in words[1:]] + [()]
    for word in words[1:]:
        s.inverse_pair(word)
    i = 2
    for w,sep in zip(words,separators):
        w0,h0 = dims(realize(w,p))
        s.borrow(i,0,packet)
        s.borrow(i+1,0,wx-w0)
        i += 2+len(w)
        s.borrow(i,1,hy-h0)
        s.borrow(i+1,1,packet)
        i += 2+len(sep)
    for time in range(l):
        i = 2
        # Each replacement has the same endpoint as the original subpath.
        spans = []
        for j,sep in enumerate(separators):
            t = work[j*l+time]
            n = 4+len(t.before)
            u,v = dims(realize(t.before,p))
            before = [(0,packet),(0,wx-u)]+realize(t.before,p)+[(1,hy-v),(1,packet)]
            require(s.path[i:i+n]==before,"piece input")
            local = Sweep(out,*s.origin(i),packet+wx-u,packet+hy-v,t.before)
            local.step(t)
            u,v = dims(realize(t.after,p))
            local.trim(wx-u,hy-v)
            require(local.path[0]==(1,packet) and local.path[-1]==(0,packet),
                    "packet balance")
            s.path[i:i+n] = local.path
            end = i+len(local.path)
            spans.append((i,end))
            i = end+len(sep)
        if time+1 < l:
            for (_,end),(next_start,_) in zip(spans,spans[1:]):
                for k in range(end-1,next_start):
                    s.exchange(k)
                for k in range(next_start-2,end-2,-1):
                    s.exchange(k)
            s.release(len(s.path)-3)
            s.release(2)
            s.borrow(2,0,packet)
            s.borrow(len(s.path)-2,1,packet)
        else:
            for start,end in reversed(spans):
                for k in (end-1,end-2,start+1,start):
                    s.release(k)
    for w in words[1:]:
        s.cancel(2,w)
    s.trim()
    require(s.path[2:-2]==realize(last,p),"panel output")
    require(s.origin(len(s.path))[1]==out.plan.H,"height drift")
    return last


def replay(plan,limit=100):
    """Expand the bounded word program to grids on the normalized board."""
    if getattr(plan,"expanded_count",plan.count) > limit:
        raise ValueError("use the arithmetic verifier for a long program")
    l,q = plan.panels
    p = plan.a*plan.b
    out = Output(plan)
    all_steps = [plan.step(i) for i in range(plan.count)]
    margin = plan.W-dims(realize(all_steps[0].before,p))[0]
    for j in range(q):
        whole = j+1 == q
        steps = all_steps[j*l*l:(j+1)*l*l]
        if not steps:
            f = all_steps[-1].after
            steps = [Step(f,f,(),0,0)]
        out.turned = bool(j%2)
        if out.turned:
            steps = [t.reflect() for t in steps]
        width = margin if whole else 5*getattr(plan,"packet",10**8)*l*p
        margin -= width
        require(margin>=0,"panel overflow")
        end = panel(out,margin,width,steps,l)
        if whole:
            require(not out.turned and end == y(plan.H)+x(plan.W),"final state")
            break
        here = margin
        top = plan.H-dims(realize(end,p))[1]
        for axis,z in end:
            size = 2*p+z%p
            if axis:
                out.rectangle(margin,top,here-margin,size)
                top += size
            else:
                here += size
                margin -= 2*p+(-z)%p
        require(margin>=0 and top == plan.H,"turn overflow")
    return out


def check_partition(plan,grids,holes):
    """Independent geometric sweep over disjoint boxes. No word data is used."""
    W,H,a,b = plan.W,plan.H,plan.a,plan.b
    area = 0
    events = []

    def box(i,X,Y,w,h):
        require(0<=X<X+w<=W and 0<=Y<Y+h<=H,"outside")
        events.append((X,1,Y,Y+h,i))
        events.append((X+w,0,Y,Y+h,i))

    for i,g in enumerate(grids):
        require((g.w,g.h) in ((a,b),(b,a)) and g.columns>0 and g.rows>0,"tile")
        box(i,g.x,g.y,g.w*g.columns,g.h*g.rows)
        area += a*b*g.columns*g.rows
    require(W*H-area == plan.k,"tile count")
    for i,(X,Y,w,h) in enumerate(holes,1):
        box(-i,X,Y,w,h)
        area += w*h
    require(area == W*H,"total area")
    active = []
    for _,start,lo,hi,i in sorted(events):
        interval = (lo,hi,i)
        if not start:
            active.remove(interval)
            continue
        j = bisect_left(active,interval)
        require((j==0 or active[j-1][1]<=lo) and
                (j==len(active) or hi<=active[j][0]),"overlap")
        insort(active,interval)
    require(not active,"unfinished sweep")
    return (W*H-plan.k)//(a*b)
