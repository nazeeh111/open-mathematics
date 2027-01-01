"""Independent path-cover verification for three layers.

No input files or external packages are needed. Each local pair is regarded as
a connection joining two components. Every completed nonempty component must
have exactly two external ends.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product


def words(s):
    return frozenset(tuple((int(x), int(y)) for x,y in zip(w[::2], w[1::2]))
                     for w in s.split())


T = words('01 02 12')
WIRE = frozenset({(), ((0, 1),)})
X0 = words('01 23 0123') | {()}
X1 = words('02 03 12 13 0123')
X2 = words('01 02 03 12 13 23 0123 0213')
X = X0, X1, X2
L = words('23 24 34 0123 0124 0134')
A = words('0123 0124 0134 02 0234 03 0324 04 12 1234 13 1324 14')


def arcs(seq):
    """All partial noncrossing matchings in a cyclic order."""
    if not seq:
        yield ()
        return
    yield from arcs(seq[1:])
    for i,v in enumerate(seq[1:], 1):
        for left, right in product(arcs(seq[1:i]), arcs(seq[i+1:])):
            yield tuple(sorted(left+right+(tuple(sorted((seq[0],v))),)))


W = frozenset(arcs((0,2,4,3,1)))-{()}
assert len(W)==20 and set(arcs((0,1,3,2)))-{()}==X2
SIX = sorted(arcs((0,1,2,5,4,3)))
assert len(SIX)==len(set(SIX))==51
NONE = frozenset()
RECORD = [(0,L,NONE,NONE), (1,A,NONE,NONE)]
for q in ['03 12','04 12','03 14','04 23','14 23','01 23','01 24','01 34','03 24','12 34']:
    RECORD.append((2, W-words(q), NONE, NONE))
for q,ls,rs in [('0213 04 14 23',W,W), ('04 13',NONE,W),
                ('02 14',W,NONE), ('02 34',W,NONE), ('13 24',NONE,W)]:
    RECORD.append((2,W-words(q),ls,rs))
Q = tuple(u for _,u,_,_ in RECORD)
WIDTH = tuple(i for i,*_ in RECORD)
Y = range(len(Q))


def admits(w,q,left=NONE,right=NONE):
    return any(i==w and v<=q and l<=left and r<=right for i,v,l,r in RECORD)


@cache
def merge_word(ext, letters, ports):
    """Merge equivalence classes. Reject cycles and any unmatched joints."""
    seen = set()
    regions = []
    ends = set()
    for lab, w in zip(letters, ports):
        for x,y in w:
            a,b = lab[x], lab[y]
            if a==b:
                return None
            new = {a,b}
            for v in (a,b):
                if v in seen and v not in ends:
                    return None
                seen.add(v)
                ends.symmetric_difference_update({v})
            rest = []
            for t in regions:
                if a in t and b in t:
                    return None
                if a in t or b in t:
                    new |= t
                else:
                    rest.append(t)
            regions = rest+[new]
    if set(ext)&seen!=ends:
        return None
    out = []
    for t in regions:
        pair = t & ends
        if len(pair)!=2:
            return None
        out.append(tuple(sorted(ext.index(a) for a in pair)))
    return tuple(sorted(out))


@cache
def glue(ext,*parts):
    assert len(set(ext))==len(ext)
    tables=tuple(z for _,z in parts)
    letters=tuple(s for s,_ in parts)
    ans=set()
    for a in product(*tables):
        word=merge_word(ext,letters,a)
        if word is not None:
            ans.add(word)
    return frozenset(ans)


def triangular():
    total=small=ends=0
    assert len(RECORD)==17
    assert glue('0123',('01h',T),('23h',T)) == X1
    for i,j in product((1,2), repeat=2):
        table=glue('0123',('0p2r',X[i]),('p1r3',X[j]))
        assert table<=X2 and (table==X2 or i==j==1)
    assert glue('012',('01yz',X2),('yz2',T))==T
    for y,i in product(Y,range(3)):
        if i+WIDTH[y]:
            t=glue('0123',('0pqr',X[i]),('p1r3s',Q[y]),('2qs',T))
            assert X[min(2,i+WIDTH[y])]<=t
            small+=1
        for j in range(3):
            if not WIDTH[y]+i+j:
                continue
            t=glue('01234',('0p2q',X[i]),('prqs4',Q[y]),('r1s3',X[j]))
            assert any(len(z)==1 and z[0][0]<2<=z[0][1] for z in t)
            ends+=1
    ear=glue('01234',('01q',T),('2q43',X2))
    for first,i,last in product(Y,range(3),Y):
        width=min(2,WIDTH[first]+i+WIDTH[last])
        if not width:
            continue
        # Store the auxiliaries in actual coordinates. The reflected action
        # is built into the second auxiliary's port lists.
        left_part=glue('01234',('0p2q4',Q[first]),('p1q3',X[i]))
        right_part=glue('01234t',('0123u',Q[last]),('4ut',T))
        main=glue('01234',('0p2qt',left_part),('p1q34t',right_part))
        if (first,i,last)==(0,1,0):
            main|=ear
        if not first+i:
            main|=RECORD[last][2]
        if not last+i:
            main|=RECORD[first][3]
        al=glue('01234',('0pts',X[i]),('p1s3u',Q[last]),('2t4u',X2)) if not first else NONE
        ar=glue('01234',('p1st',X[i]),('0p2su',Q[first]),('3t4u',X2)) if not last else NONE
        assert admits(width,main,al,ar),(first,i,last)
        total+=1
    assert (total,small,ends)==(866,50,152)
    print('Triangle branches, closures, red ends',total,small,ends,flush=True)


def quadrangles():
    """Group the three Y slots and the central quadrilateral by halves."""
    central=[glue('abcd024',('abcd1',Q[j]),('0142',X2)) for j in Y]
    left={(i,a):glue('abcd0',('aubv0',Q[i]),('ucvd',X[a]))
          for i,a in product(Y,range(3))}
    right={(b,k):glue('abcd2',('aubv',X[b]),('ucvd2',Q[k]))
           for b,k in product(range(3),Y)}
    count=0
    for (i,a),lt in left.items():
        for j,C in enumerate(central):
            half=glue('ABCD24',('ABpq0',lt),('pCqD024',C))
            for (b,k),rt in right.items():
                w=min(2,WIDTH[i]+WIDTH[j]+WIDTH[k]+a+b)
                if not w:
                    continue
                value=glue('01234',('02pqz4',half),('pq13z',rt))
                assert admits(w,value),(i,a,j,b,k)
                count+=1
    assert count==44216
    print('Quadrilateral chambers',count,flush=True)


# A six-port table is encoded by the bits of a natural number. The first
# three ports are on the left, the last three on the right.
INDEX = {m:1<<i for i,m in enumerate(SIX)}


def enc(table):
    return sum(INDEX[t] for t in table)


@cache
def dec(bits):
    return frozenset(t for t,b in INDEX.items() if bits & b)


@cache
def product_one(index,right):
    return enc(glue('012345',('012uvw',frozenset([SIX[index]])),('uvw345',dec(right))))


@cache
def times(left,right):
    out=0
    while left:
        bit=left&-left
        left-=bit
        out|=product_one(bit.bit_length()-1,right)
    return out


def chain(ts):
    value=ID
    for t in ts:
        value=times(value,t)
    return value


def station(y):
    return enc(glue('012345',('0314a',Q[y]),('a25',T)))


P=tuple(enc(glue('012345',('0314',s),('25',WIRE))) for s in X)
J=tuple(map(station,Y))
H=enc(glue('012345',('03',WIRE),('1425',X2)))
ID=P[0]
Z,R=(0,0),(1,0)
LETTERS=tuple(product(range(3),Y))


@cache
def cap(bits):
    return glue('01234',('02a13b',dec(bits)),('ab4',T))


@cache
def singles(bits,tri):
    options=(('u01v23',dec(bits)),('uv4',T)) if tri else (('u01u23',dec(bits)),)
    answer=glue('01234' if tri else '0123',*options)
    return sum(len(q)==1 for q in answer)


def initial(y):
    return (J[y], ID if y==0 else 0, WIDTH[y], 1)


def augment(state,letter):
    i,y=letter
    s,back,w,n=state
    next_back=times(s,P[i])
    next_s=times(next_back,J[y])
    if letter==Z:
        next_s|=times(back,H)
    return next_s, (0 if y else next_back), min(2,w+i+WIDTH[y]), min(3,n+1)


def opened(states):
    counts=Counter()
    for t,_,w,n in states:
        if n<2:
            continue
        for l,r,tri in product(range(3),range(3),range(2)):
            if l+w+r+tri<2:
                continue
            # Right-associate the product.
            ans=singles(times(P[l],times(t,P[r])),tri)
            assert ans
            counts[ans]+=1
    assert sum(counts.values())==20374
    print('End tests',sum(counts.values()),sorted(counts.items()),flush=True)


def protected_rules():
    q=times(P[1],J[0])
    assert chain([q]*3)==chain([q]*6)
    # Any ordinary transfer on a block of at least two leaves is
    # contained in H. Repeated H and a possible extra J realize H.
    jj=times(J[0],J[0])
    print('Row counts',[(n,len(dec(chain([q]*n)))) for n in range(7)])
    print('Zero blocks',len(dec(jj)),len(dec(H)),len(dec(times(H,H))),
          len(dec(times(J[0],H)|times(H,J[0]))))
    assert jj & ~H==0 and times(H,J[0]) & ~H==0
    # Enumerate the two successive profiles until the first repetition.
    # Either end can use a disjoint two-station wheel.
    a,b=ID,J[0]
    done=set()
    while (a,b) not in done:
        done.add((a,b))
        a,b=b,times(b,J[0])|times(a,H)
        assert b==H


def automaton():
    """Explore the transfer graph and build the language of exceptional words."""
    starts=list(map(initial,Y))
    states=list(dict.fromkeys(starts))
    ids={v:i for i,v in enumerate(states)}
    graph=[]
    parents=defaultdict(set)
    for h,x in enumerate(states):
        row=[]
        for letter in LETTERS:
            to=augment(x,letter)
            if to not in ids:
                ids[to]=len(states)
                states.append(to)
            k=ids[to]
            parents[k].add(h)
            row.append(k)
        graph.append(tuple(row))
    bad={i for i,(bits,_,w,n) in enumerate(states) if n>=3 and w and not admits(w,cap(bits))}
    live=set(bad)
    todo=list(live)
    while todo:
        for p in parents[todo.pop()]-live:
            live.add(p)
            todo.append(p)
    assert (len(states),len(bad),len(live))==(1150,54,95)
    print('States, bad, live',len(states),len(bad),len(live),flush=True)
    opened(states)
    for label,period in ((Z,1),(R,3)):
        j=LETTERS.index(label)
        images=list(range(len(states)))
        for _ in range(3):
            images=[graph[a][j] for a in images]
        more=images
        for _ in range(period):
            more=[graph[a][j] for a in more]
        assert images==more
    # A positive counter means a run of R. Negative counts a run of Z.
    # Construct the reachable reduced graph and eliminate its sinks.
    first=[(ids[v],0) for v in starts if ids[v] in live]
    queue=set(first)
    children={}
    while queue:
        state,count=queue.pop()
        branches=[]
        for edge,child in zip(LETTERS,graph[state]):
            if child not in live:
                continue
            c=0
            if edge==R:
                c=max(0,count)+1
            if edge==Z:
                c=min(0,count)-1
            if -3<=c<=12:
                branches.append((edge,(child,c)))
        children[state,count]=branches
        queue.update(child for _,child in branches if child not in children)
    suffixes={}
    while len(suffixes)<len(children):
        ready={v for v,row in children.items() if v not in suffixes
               and all(t in suffixes for _,t in row)}
        assert ready,'cycle in the reduced graph'
        for v in ready:
            options=[((),v[0])] if v[0] in bad else []
            for letter,t in children[v]:
                options.extend(((letter,)+w,r) for w,r in suffixes[t])
            suffixes[v]=tuple(options)
    words={}
    for i,h in enumerate(starts):
        v=ids[h],0
        if v[0] in live:
            for suffix,target in suffixes[v]:
                words[((-1,i),)+suffix]=states[target]
    assert len(words)==290
    print('Reduced vertices, bad words, longest word',len(children),len(words),
          max(map(len,words)),flush=True)
    return words

def guards(word):
    # Return both the protected triples and all their positions.
    chunks=[]
    for j,e in enumerate(word):
        if e not in (Z,R) or (j>0 and word[j-1]==e):
            continue
        size=3 if e==Z else 10
        if word[j:j+size]==(e,)*size:
            chunks.append((e, j+size-3))
    return chunks, {s+t for _,s in chunks for t in range(3)}


def ordinary(word,protected):
    """Direct products, using no red wheels, with one missing triangle."""
    slots=[]
    for j,(i,y) in enumerate(word):
        if j:
            if i!=1 or j in protected:
                slots.append((P[i],[]))
            else:
                # Dropping the lower input leaves a single upper path,
                # and vice versa. The separate third wire is optional.
                top_only=enc(glue('012345',('03',words('01')),('25',WIRE)))
                mid_only=enc(glue('012345',('14',words('01')),('25',WIRE)))
                slots.append((P[1],[(('s',j),top_only),(('t',j),mid_only)]))
        choices=[]
        if j not in protected:
            # No blue triangle. The red side of this Y cannot be active.
            choices.append((('b',j),enc(glue('012345',('0314u',Q[y])))))
            if not y:
                # Remove the leaf triangle only, retaining the blue one.
                choices.append((('c',j),enc(glue('012345',('25',words('01')),('03',WIRE)))))
        slots.append((J[y],choices))
    # Track all single omissions in parallel while reading left to right.
    direct=ID
    partial={}
    for table,variants in slots:
        partial={k:times(q,table) for k,q in partial.items()}
        for k,v in variants:
            partial[k]=times(direct,v)
        direct=times(direct,table)
    routes={k:cap(v) for k,v in partial.items()}
    routes['end',-1]=glue('01234',('02a13b',dec(direct)))
    return routes


def layout(word,protected):
    """Return ordinary side incidences and the links known to be complete."""
    n=len(word)
    top=0
    blue=1
    green=lambda i:i+2
    red=lambda i:-1-i
    g=0
    ordinary_faces={}
    hidden=set()

    def record(name,j,a,b,c):
        if j in protected:
            hidden.update([a,b,c])
        else:
            ordinary_faces[name,j]=(a,b,c)

    for j,(i,y) in enumerate(word):
        if i==1:
            record('s',j,red(j),green(g),green(g+1))
            record('t',j,top,green(g),green(g+1))
        elif i==2:
            hidden.update([red(j),top,green(g),green(g+2)])
        g+=max(i,0)
        record('b',j,blue,red(j),red(j+1))
        if y:
            hidden.update([red(j),red(j+1),top,green(g),green(g+WIDTH[y])])
        else:
            record('c',j,green(g),red(j),red(j+1))
        g+=WIDTH[y]
    record('end',-1,blue,red(0),red(n))
    outer={top,green(0),green(g),red(0),red(n)}
    assert len(outer)==5
    sides=defaultdict(set)
    deg=Counter()
    for name,tri in ordinary_faces.items():
        deg.update(tri)
        for edge in combinations(sorted(tri),2):
            sides[edge].add(name)
    assert max(map(len,sides.values()))==2
    exact={v:d for v,d in deg.items() if v not in hidden|outer}
    assert min(exact.values(),default=4)>=4
    return {e:n for e,n in sides.items() if len(n)==2},outer,exact


def possible(required,layout_data):
    """Eliminate vertices by assigning all of their incident orientations.

    For each site form its complete list of allowed incoming subsets. An edge
    has a bit set when directed to its smaller end. When processing a site,
    discard inconsistent patterns at all other sites. At most two boundary
    sites can have an incoming side. No a priori convex corners are chosen.
    """
    sides,boundary,exact=layout_data
    local=defaultdict(list)
    for i,(v,w) in enumerate(sorted(required)):
        local[v].append((1<<i,(v,w)))
        local[w].append((1<<i,(v,w)))
    states=[]
    for v,star in local.items():
        bits=sum(k for k,e in star)
        flips=sum(k for k,e in star if e[1]==v)
        restricted=v in boundary or exact.get(v,0)>=5
        max_in=min(len(star),2 if restricted else 4)
        min_in=max(0,len(star)+3-exact[v]) if v in exact else 0
        allowed=[]
        for n in range(min_in,max_in+1):
            for inc in combinations(star,n):
                if restricted and n==2 and sides[inc[0][1]].isdisjoint(sides[inc[1][1]]):
                    continue
                allowed.append((sum(k for k,e in inc)^flips, int(v in boundary and n > 0)))
        if not allowed:
            return False
        states.append((bits,allowed))

    def visit(todo,touched):
        if not todo:
            return True
        j=min(range(len(todo)),key=lambda i:len(todo[i][1]))
        bits,choices=todo[j]
        other=todo[:j]+todo[j+1:]
        for assigned,pay in choices:
            total=pay+touched
            if total>2:
                continue
            smaller=[]
            for mask,opts in other:
                joint=bits&mask
                new=[(m,w) for m,w in opts if (m^assigned)&joint==0 and total+w<=2]
                if not new:
                    break
                smaller.append((mask,new))
            else:
                if visit(smaller,total):
                    return True
        return False
    return visit(states,0)


def fixes(word,state):
    t,_,width,n=state
    assert n==3 and not admits(width,cap(t))
    chunks,blocked=guards(word)
    if len(word)==3:
        # All such positive-width words use the earlier quadrangle check.
        assert not chunks
        return 'quadrangle'
    seen=cap(t)
    omitted=ordinary(word,blocked)
    data=layout(word,blocked)
    sides=data[0]

    def requests(q):
        return frozenset(edge for edge,incident in sides.items()
                         if any(q in omitted[k] for k in incident))

    choices={q:requests(q) for q in W-seen}
    undecided={q for q,sides0 in choices.items() if possible(sides0,data)}
    if admits(width,W-undecided):
        return 'single'
    # Start with the empty set. Branch on one missing request from each
    # admissible target. This constructs the minimal transversals directly.
    family={frozenset()}
    for size,profile,left,right in RECORD:
        if size!=width or left or right:
            continue
        candidates={M|{q} for M in family for q in profile&undecided}
        family={M for M in candidates if not any(N<M for N in candidates)}
    for M in family:
        assert len(M)>=2
        assert not possible(set().union(*(choices[q] for q in M)),data)
    return 'joint'


def main():
    triangular()
    quadrangles()
    protected_rules()
    cases=automaton()
    result=Counter(fixes(word,state) for word,state in cases.items())
    print('Repair classes',sorted(result.items()))
    assert result=={'quadrangle':19,'single':266,'joint':5}
    print('Words with a protected triple',sum(bool(guards(w)[0]) for w in cases))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    main()
