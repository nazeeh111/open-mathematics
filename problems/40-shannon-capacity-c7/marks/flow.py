"""Check the data for repeated use of anchors. All arithmetic is integral.

The 19 rows are indexed by the empty type and eighteen (width,role) pairs.
At each node of a product we retain a value and eighteen sums of values
times the number of uses of each type. This is automatic differentiation
in formal variables marking the parent requests.
"""
from collections import Counter,defaultdict
from hashlib import sha256
from math import prod
from pathlib import Path
import json
from raw import DEN,check,times,list_books
from program import inputs,prepare,HERE
from groups import panels,normal,nth

TYPES=tuple((k,r) for k in range(1,10) for r in (0,1))
ALL=((),)+TYPES
G=10**45
UNIT=10**75
PROB=10**42
EDGE={(0,1),(0,3),(1,4),(2,3),(2,4)}


def instructions(plan):
    check(len(plan['x'])==18 and all(type(v) is int and 0<v<2*DEN for v in plan['x']),
          'prices')
    check(type(plan['numerator']) is int and 3*DEN<plan['numerator']<4*DEN,'rate')
    widths=[]
    need=set()
    check(1<=len(plan['policies'])<=512,'policy count')
    for rows in plan['policies']:
        check(1<=len(rows)<=512 and sum(a[0] for a in rows)==PROB,'probability')
        ks=set()
        for n,j,*b in rows:
            check(all(type(x) is int for x in [n,j,*b]) and n>0 and 0<=j<len(b)<=4,
                  'instruction')
            check(all(1<=k<=9 for k in b) or len(b)==1 and -9<=b[0]<0,'list widths')
            need.add(tuple(b))
            ks.add(abs(b[j]))
        k,=ks
        widths.append(k)
    return widths,need


def entries(doc,plan,g,mark,widths):
    """Collect the right rows and independently require agreement of schedules.

    After excluding all fixed comparisons, visit the remaining required
    pairs directly. A policy index must agree at the first unequal tag.
    """
    check(tuple(map(tuple,doc['scheme']['rows']))==((0,0),(1,2),(2,3),(3,4),(4,1)),
          'index pairs')
    rows=[]
    by=[]
    seen=set()
    for i,group in enumerate(doc['blocks']):
        table=defaultdict(Counter)
        for plain,v,order in group:
            cls=plan['tags'][len(rows)]
            tags=tuple((j,*mark[v[j]]) for j in order)
            for c,(j,k,a) in zip(cls,tags,strict=True):
                check(type(c) is int and 0<=c<len(widths) and widths[c]==k,'policy width')
                seen.add(c)
            key=tuple((c,t[-1]) for c,t in zip(cls,tags,strict=True))
            table[key].update(times(*(g.value[p] for p in v)))
            rows.append((v,i,tags,cls))
        check(table[()] and len(table)<10000,'right table')
        by.append({s:dict(a) for s,a in table.items()})
    check(len(plan['tags'])==len(rows)==6329 and seen==set(range(len(widths))),'row addressing')
    groups=[0]*5
    parts=[defaultdict(int) for _ in range(3)]
    for i,(v,b,tags,cls) in enumerate(rows):
        groups[b]|=1<<i
        for j,x in enumerate(v):parts[j][x]|=1<<i
    neighbors=[sum(groups[j] for j in range(5) if i==j or (min(i,j),max(i,j)) in EDGE)
               for i in range(5)]
    avoid=[{x:sum(bit for y,bit in col.items() if g.gap(x,y)) for x in col} for col in parts]
    hits=Counter()
    for i,(v,b,tags,cls) in enumerate(rows):
        mask=neighbors[b]&((1<<i)-1)
        for j,x in enumerate(v):mask&=~avoid[j][x]
        while mask:
            bit=mask&-mask
            mask-=bit
            _,_,other,choice=rows[bit.bit_length()-1]
            for j,(x,y) in enumerate(zip(tags,other)):
                check(cls[j]==choice[j],'different policies on a compared mark')
                if x==y:continue
                check(x[:2]==y[:2] and x[2]!=y[2],'unaligned conditional comparison')
                hits[j]+=1
                break
            else:raise ValueError('missing conditional comparison')
    print('required policy matches',dict(hits),'right signatures',list(map(len,by)),flush=True)
    return by


def books(doc,frames,sides,need):
    letters={int(k):v.copy() for k,v in doc['auxiliary']['rowsets'].items()}
    letters[4]=['ZVAB' if t=='NVAB' else t for t in letters[4]]
    values=list_books(frames,letters,{b for b in need if len(b)>1})
    for b in need:
        if len(b)!=1:continue
        k=b[0]
        if k<0:
            values[b]={(0,):{0:1}}
        elif k==1:
            _,N,A,D,*_=doc['factors']
            values[b]={(0,):{1:len(N)},(1,):{1:len(A)+len(D)}}
        else:
            values[b]={(a,):v for a,v in enumerate(sides[k])}
    check(set(values)==need,'all lists covered')
    return values


def digest(right,joint):
    obj=[(i,k,s,d,a) for i,table in enumerate((dict(enumerate(right)),joint))
         for k,t in table.items() for s,v in t.items() for d,a in v.items()]
    return sha256(json.dumps(sorted(obj)).encode()).hexdigest()


def unit(v):
    return (v,)+(0,)*18


def add(terms):
    acc=[0]*19
    for t in terms:
        for i,n in enumerate(t):acc[i]+=n
    return tuple(acc)


def scale(v,x):
    return tuple(v*n for n in x)


def cross(x,y):
    return (x[0]*y[0],)+tuple(x[0]*n+m*y[0] for m,n in zip(x[1:],y[1:],strict=True))


def valuation(a,degree=60):
    v=[10**350]
    for _ in range(degree):v.append(v[-1]*DEN**5//a**5)
    def weight(p):
        check(all(0<=i<=degree and n>0 for i,n in p.items()),'degree')
        return sum(v[i]*n for i,n in p.items())//10**305
    return weight


def requests(plan,joint,weight,record=None):
    x=dict(zip(TYPES,plan['x'],strict=True))
    terms=defaultdict(list)
    for i,lines in enumerate(plan['policies']):
        for n,j,*b in lines:
            for a,p in joint[tuple(b)].items():
                reserve=tuple(t for k,t in enumerate(zip(b,a,strict=True)) if k!=j)
                amount=n*weight(p)*prod(x[t] for t in reserve)//(PROB*DEN**len(reserve))
                check(amount>0,'zero request')
                terms[i,a[j]].append(scale(amount,(1,)+tuple(reserve.count(t) for t in TYPES)))
                if record is not None:
                    record.setdefault('instructions',defaultdict(list))[i,a[j]].append((amount,reserve))
    return {key:add(v) for key,v in terms.items()}


def step(doc,left,right,D,weight,pack,record=None):
    def fill(s,v):
        value=unit(weight(v)*G**(2-len(s)))
        for m in s:value=cross(value,D.get(m,unit(0)))
        return value
    products=[{s:fill(s,v) for s,v in row.items()} for row in right]
    r=[add(row.values()) for row in products]
    U=defaultdict(list)
    for i,j in doc['scheme']['rows']:
        for s,p in left[i].items():U[s].append(scale(weight(p),r[j]))
    U={s:add(v) for s,v in U.items()}
    h={s:v[0]//G**3 for s,v in U.items()}
    check(min(h.values())>0 and len(U)==139,'local masses')
    pairs=sorted({(sig[0],sig[1][0]) for sig in U if len(sig)==2})
    check(len(pairs)==60,'secondary type pairs')
    # Each contribution has a rounded mass, then weighted mean terms
    # with a numerator and positive denominator, still exact.
    contributions=defaultdict(list)
    for t in ALL:
        key=(t,) if t else ()
        v=U[key]
        contributions[t].append((h[key],[(h[key],v,v[0])]))
    for t,k in pairs:
        m,code=pack(k,normal(k,t[0],1))
        a,b=[(t,(k,i)) for i in (0,1)]
        terms=[weight(code.get(j,{}))*h[a]**(m-j)*h[b]**j for j in range(m+1)]
        total=sum(terms)
        value=nth(total//G,m)
        check(0<value and G*value**m<=total<G*(value+1)**m,'secondary root')
        marked=sum(i*z for i,z in enumerate(terms))
        parts=[(value*d,U[s],m*total*U[s][0])
               for s,d in ((a,m*total-marked),(b,marked))]
        contributions[t].append((value,parts))
        if record is not None:
            record.setdefault('secondary',{})[t,k]=(value,m,terms)
    Y=[sum(a for a,_ in contributions[t]) for t in ALL]
    def matrix(up):
        V=[]
        for t,c in zip(ALL,Y,strict=True):
            row=[0]*18
            for _,parts in contributions[t]:
                for m,v,n in parts:
                    den=n*c
                    for i,a in enumerate(v[1:]):
                        row[i]+=(UNIT*m*a+up*(den-1))//den
            V.append(row)
        return V
    if record is not None:
        record.update(parts=contributions,values=Y,products=products,U=U,
                      left=[{s:weight(p) for s,p in row.items()} for row in left],
                      indices=doc['scheme']['rows'])
    return Y,matrix(0),matrix(1)


def enclose(M,upper):
    # Unmarked count set equal to 1. Iterate on the grid until
    # the rounded map fixes the vector. Add a strict slack in the
    # upper calculation to prove that the linear part is contracting.
    v=[0]*18
    cols=list(zip(*M[1:],strict=True))
    for step in range(2000):
        nextrow=[a+sum(x*y for x,y in zip(col,v,strict=True))//UNIT+2*upper
                 for a,col in zip(M[0],cols,strict=True)]
        if nextrow==v:
            check(min(v)>0,'missing first type')
            return [UNIT]+v
        check(max(nextrow)<10*UNIT and all(x<=y for x,y in zip(v,nextrow)),
              'iteration range')
        v=nextrow
    raise ValueError('no invariant box')


def verify(plan,Y,low,high):
    lo,hi=enclose(low,0),enclose(high,1)
    check(all(a<=b for a,b in zip(lo,hi,strict=True)),'empty interval')
    check(max(b-a for a,b in zip(lo,hi))<10**8,'wide interval')
    # Numerators of upper bounds for q and the products A_k*x_s,
    # all with denominator DEN*sum(lo).
    sub=[DEN*UNIT]+[x*(hi[1+2*(i//2)]+hi[2+2*(i//2)]) for i,x in enumerate(plan['x'])]
    gain=[10**35*(c*DEN*sum(lo)-G*v)//(G*v) for c,v in zip(Y,sub,strict=True)]
    check(min(gain)>10**23,'insufficient common gain')
    print('flow interval widths',max(b-a for a,b in zip(lo,hi)),'units',UNIT,flush=True)
    print('least relative gain in units of 10^-35',min(gain),'at',ALL[gain.index(min(gain))],flush=True)
    return dict(rate=plan['numerator'],low=lo,high=hi,weights=Y,margins=gain)


def run(doc,prepared,plan,debug=False,record=None):
    left,plain,frames,g,markers,sides=prepared
    widths,need=instructions(plan)
    right=entries(doc,plan,g,markers,widths)
    joint=books(doc,frames,sides,need)
    print('policies',len(widths),'lists',len(joint),'profiles',sum(map(len,joint.values())),
          digest(right,joint),flush=True)
    weight=valuation(plan['numerator'])
    D=requests(plan,joint,weight,record)
    pack=panels(doc['auxiliary'],frames)
    Y,low,high=step(doc,left,right,D,weight,pack,record)
    for t in TYPES:
        check(any(any(s and s[0]==t for s in left[i]) and () in right[j]
                  for i,j in doc['scheme']['rows']),'fixed completion')
    check(any(() in left[i] and () in right[j] for i,j in doc['scheme']['rows']),
          'unmarked root')
    out=verify(plan,Y,low,high)
    if debug:out.update(lower_matrix=low,upper_matrix=high)
    print('PASS stationary test',plan['numerator'],flush=True)
    return out


if __name__=='__main__':
    doc=inputs()
    a=json.loads((HERE/'allocation.json').read_bytes())
    check(a['numerator']==3258850165564000000000000000000,'published threshold')
    out=run(doc,prepare(doc,True),a)
    check(out==json.loads((HERE/'result.json').read_bytes()),'flow output')
    from check import compare,FINAL,STANDARD
    compare(a['numerator'],FINAL)
    check(100*3**99*(a['numerator']-STANDARD)>DEN,'Mira floor comparison')
