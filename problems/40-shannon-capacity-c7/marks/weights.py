"""Integer audit of target and anchor allocations.

The value and nine derivatives of each expression have a common scale
depending only on its stage. The derivatives count uses by width.
"""
from math import prod,isqrt
from collections import Counter,defaultdict
from raw import mass,check,STANDARD,DEN,DIRECTIONS

G=10**45
TYPES=tuple((k,r) for k in DIRECTIONS for r in (0,1))


def quart(n):
    return isqrt(isqrt(n))


def spans(u):
    return sum(w for w,e in u)


def bookkeeping(layout,blocks,plain,joint,a=STANDARD,b=DEN):
    conf=layout['rows']
    def value(p,k):return mass(p,k,a,b)
    def weight(m,k):return (m*G)//a**(5*k)
    # The local block values omit all marked positions.
    raw=[{s:value(p,30-spans(s)) for s,p in d.items()} for d in blocks]
    other=[value(p,30) for p in plain]
    left=Counter()
    for x,y in conf:
        for s,v in raw[x].items():left[s]+=v*other[y]
    anchor={s:left[s,] for s in TYPES}
    bins={w:{tuple(zip(w,r,strict=True)):value(p,sum(w)) for r,p in h.items()}
          for w,h in joint.items()}
    pairs=sorted({(s[0],s[1][0]) for s in left if len(s)==2})
    for tag,k in pairs:
        vals=bins[(k,)*4]
        cost=sum(q*prod(left[tag,r] for r in typ) for typ,q in vals.items())
        check(cost>0,'secondary contribution')
        anchor[tag]+=quart(cost)
    c={s:weight(v,60-s[0]) for s,v in anchor.items()}
    c[()]=weight(left[()],60)
    check(0<c[()]<G and min(c.values())>0,'anchor weights')
    h={w:{roles:weight(x,sum(w)) for roles,x in d.items()} for w,d in bins.items()}
    local=[{s:weight(x,30-spans(s)) for s,x in d.items()} for d in raw]
    return c,h,local,pairs


def add(x,y):
    return tuple(a+b for a,b in zip(x,y,strict=True))


def scale(n,x):
    return tuple(n*v for v in x)


def constant(n):
    return (n,)+(0,)*9


def multiply(x,y):
    return (x[0]*y[0],)+tuple(x[0]*b+y[0]*a for a,b in zip(x[1:],y[1:],strict=True))


def sum_terms(terms):
    out=constant(0)
    for t in terms:out=add(out,t)
    return out


def fill(profiles,get):
    def term(r,w):
        x=constant(w)
        for i,t in enumerate(r):
            x=multiply(x,get(i,t))
        return x
    return sum_terms(term(r,w) for r,w in profiles.items())


def audit(layout,c,h,local,pairs,strict=True,debug=False):
    delta=layout['denominator']
    g=dict(zip(DIRECTIONS,layout['prices'],strict=True))
    check(delta>0 and min(g.values())>0,'price signs')
    # All coordinates of D use the same denominator G.
    d={s:constant(0) for s in TYPES}
    probs=Counter()
    for n,i,*w in layout['right']:
        check(n>0 and 0<=i<len(w)<=4,'right rule')
        probs[w[i]]+=n
        take=w[:i]+w[i+1:]
        den=delta*prod(g[k]*G for k in take)
        for seq,v in h[tuple(w)].items():
            num=n*v*prod(c[t]*delta for j,t in enumerate(seq) if j!=i)
            amount=num//den
            d[seq[i]]=add(d[seq[i]],scale(amount,(1,)+tuple(take.count(k) for k in DIRECTIONS)))
    check(all(probs[k]==delta for k in DIRECTIONS),'total probability')
    # Pad right-block terms with fewer than two variables to scale G^3.
    def right(s,v):
        x=constant(v*G**(2-len(s)))
        for t in s:x=multiply(x,d[t])
        return x
    y=[sum_terms(right(s,v) for s,v in group.items()) for group in local]
    u=defaultdict(lambda:constant(0))
    for i,j in layout['rows']:
        for s,num in local[i].items():u[s]=add(u[s],scale(num,y[j]))
    U=G**4
    # The expression for four secondary marks has denominator G U^4.
    # All first-mark expressions use the denominator E.
    W=G*U**4
    E=4*G*W
    e={t:scale(E//U,u[t,]) for t in TYPES}
    for s,k in pairs:
        y=fill(h[(k,)*4],lambda j,t:u[s,t])
        check(y[0]>0,'secondary target group')
        mult=quart(G**4*W**3//y[0]**3)
        check(mult>0 and mult**4*y[0]**3<=G**4*W**3,'rounded fourth root')
        e[s]=add(e[s],scale(mult,(4*y[0],)+y[1:]))
    z=Counter()
    for n,*w in layout['left']:
        check(n>0 and 1<=len(w)<=4,'left frequencies')
        for k in w:z[k]+=n
    z[0]=delta-sum(z.values())
    check(all(z[k]>0 for k in range(10)),'first width masses')
    # Retain separately the exact value of each term and the probabilities.
    uses=[(z[0],u[()],U,())]
    for n,*w in layout['left']:
        f=fill(h[tuple(w)],lambda j,t:e[t])
        uses.append((n,f,G*E**len(w),tuple(w)))
    check(all(y[0]>0 for n,y,den,w in uses),'positive target groups')
    # Cross multiply the mean counts once for all nine coordinates.
    factors=[v[0] for n,v,den,w in uses]
    common=prod(factors)
    demand=sum_terms(scale(n*(common//v[0]),v) for n,v,den,w in uses)
    total=sum(demand[1:])
    check(min(demand[1:])>0,'anchor usage')
    # K = total * G / ((G-u)*common*delta).
    margin0=G*(delta*u[()][0]-z[0]*U)//(delta*U)
    margins=[G*(v[0]*delta**len(w)-den*prod(z[k] for k in w))//
             (den*prod(z[k] for k in w)) for n,v,den,w in uses[1:]]
    gap=[G*(total*G*g[k]-demand[k]*delta*(G-c[()]))//
         ((G-c[()])*common*delta*delta) for k in DIRECTIONS]
    if strict:check(margin0>0 and min(margins)>=0 and min(gap)>=0,'allocation')
    if debug:
        print('target',margin0,margins,'supply',gap,flush=True)
        print('unmarked',c[()]/G,'anchor ratio',total*G/((G-c[()])*common*delta),flush=True)
        print('right marks',[(k,d[k,0][0]/G,d[k,1][0]/G) for k in DIRECTIONS])
        print('first q/p',[(k,c[k,1]/c[k,0],e[k,1][0]/e[k,0][0]) for k in DIRECTIONS])
    return (margin0,min(margins),min(gap)),(uses,z,demand,common,dict(u),d,e)


def entropy(layout,c,state,scale=10**35):
    """Natural logarithm of the certified factor per target, lower rounded.

    log(x) >= 1-1/x for each positive ratio. Individual logarithms may
    have either sign. All terms below are floors of signed fractions.
    """
    uses,z,demand,common,_,_,_=state
    delta=layout['denominator']
    total=sum(demand[1:])
    price=layout['prices']
    target=[]
    for n,v,den,w in uses:
        a,b=(v[0]*delta**len(w),den*prod(z[k] for k in w)) if w else (v[0]*delta,den*z[0])
        target.append(scale*n*(a-b)//(delta*a))
    reserve=[]
    for k,x in enumerate(demand[1:]):
        a=total*G*price[k]
        b=x*delta*(G-c[()])
        reserve.append(scale*x*(a-b)//(delta*common*a))
    return sum(target)+sum(reserve),target,reserve
