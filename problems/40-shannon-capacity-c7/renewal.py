"""Build and check the short family, its finite filling and its recurrence.

Only the pre-existing token dictionary and the checked physical side counts
are needed. The 700-coordinate placement supplies a comparison. No claim
about how the templates were discovered is an assumption of this checker.
"""
from collections import Counter
import json
from math import comb, prod
from verify import DATA, Grammar, check, read, root_floor

WIDTH = 350
BLOCKS = WIDTH//5
TRIPLE = (40,80,55)


def scaled(coeff, value, base):
    return sum(c*value**h * base**(WIDTH-h) for h,c in coeff.items())


def bracket(coeff, digits=36):
    base = 10**digits
    # Use a low-precision real calculation only to suggest a starting
    # point. The two signs are checked by integer arithmetic below.
    from decimal import Decimal, localcontext
    with localcontext() as ctx:
        ctx.prec = digits+15
        q = Decimal('3.26')
        for _ in range(20):
            weights = [(WIDTH-h,Decimal(c)/q**(WIDTH-h)) for h,c in coeff.items()]
            error = sum(y for k,y in weights)-1
            if abs(error)*base < Decimal('0.000001'):
                break
            q += q*error/sum(k*y for k,y in weights)
        a = int(q*base)
    b = a+1
    if scaled(coeff,a,base)<=a**WIDTH or scaled(coeff,b,base)>=b**WIDTH:
        a,b = 3*base, 4*base
        while a+1 < b:
            m = (a+b)//2
            if scaled(coeff,m,base)>m**WIDTH:
                a = m
            else:
                b = m
    check(a**WIDTH < scaled(coeff,a,base) and scaled(coeff,b,base) < b**WIDTH,
          'root bracket')
    return str(a)[0]+'.'+str(a)[1:]


def certify(coeff):
    check(coeff and all(type(h) is int and 0<=h<WIDTH and h%5==0 and
                        type(c) is int and c>0 for h,c in coeff.items()),'template counts')
    lower = bracket(coeff)
    base = 10**30
    value = int(lower.replace('.',''))//10**6
    A,B = value**5, base**5
    L = 10**32
    E = 2*L
    V = scaled(coeff,value,base)
    check(A >= 367*B and (L+BLOCKS)*A**BLOCKS <= E*(367*B)**BLOCKS,'initial range')
    check((L+BLOCKS)*A**BLOCKS <= L*V,'recurrence growth')
    return dict(coefficients={str(h):str(c) for h,c in sorted(coeff.items())},
                lower=lower, numerator=str(value), scale=str(base),
                L=str(L), blocks=str(E), dimension=str(5*E))


def counts(coeff, n):
    """Compute all exact sizes through n blocks, for practical n."""
    check(type(n) is int and n>=0,'nonnegative number of blocks')
    ans = []
    for i in range(n+1):
        ans.append(367**i if i<BLOCKS else sum(c*ans[i-BLOCKS+h//5] for h,c in coeff.items()))
    return ans


def family(g, instructions):
    """The input is the original grammar with its 126 populated tokens.

    This operation also retains a flat description for random access.
    A complete free triple can be filled jointly in the finite construction.
    """
    check(set(instructions)=={'rows','filler175'},'template instructions')
    rows = instructions['rows']
    raw = instructions['filler175']
    n = len(g.tokens)
    check(n==126,'input dictionary')
    def literal(t,w):
        check(type(t) is int and 0<=t<n and g.widths[g.tokens[t]]==w,'template token')
        return g.tokens[t]
    filler = [tuple(literal(t,w) for t,w in zip(r,TRIPLE,strict=True)) for r in raw]
    check(filler and rows,'empty certificate')
    f175 = g.union(filler,TRIPLE)
    j,q = g.sides['8']
    f40 = g.union([(g.leaf('inside','8',40,j-q),),(g.leaf('outside','8',40,q),)],(40,))
    f80 = g.union([(literal(81,80),),(literal(80,80),)],(80,))
    free = {}
    for width,u in [(40,f40),(80,f80),(175,f175)]:
        label = g.leaf('free',str(width),width,g.weights[u])
        check(g.fillings.setdefault(label,u)==u,'inconsistent fillers')
        free[width] = label
    def triple(r):
        check(len(r)==3 and all(type(t) is int for t in r),'template triple')
        if r==[-1,-1,-1]:
            return free[175],(free[175],)
        tags=[]
        for t,w in zip(r,TRIPLE,strict=True):
            if t==-1:
                check(w in free,'unsupported hole')
                tags.append(free[w])
            else:
                tags.append(literal(t,w))
        return g.union([tuple(tags)],TRIPLE),tuple(tags)
    coeff=Counter()
    flat=[]
    grouped=[]
    for r in rows:
        check(type(r) is list and len(r)==6,'template width')
        (a,u),(b,v)=triple(r[:3]),triple(r[3:])
        grouped.append((a,b))
        x=u+v
        flat.append(x)
        h=sum(g.widths[i] for i in x if i in g.fillings)
        coeff[h]+=prod(g.weights[i] for i in x if i not in g.fillings)
    g.template_rows=flat
    g.template_coeff=dict(coeff)
    g.template_final=grouped
    g.template_root=g.union(grouped,(175,175))
    g.template_mass=g.weights[g.template_root]
    profile=certify(coeff)
    value,base=map(int,(profile['numerator'],profile['scale']))
    check(value**WIDTH>g.template_mass*base**WIDTH,'finite and recursive rates')
    return dict(dimension=WIDTH,M=str(g.template_mass),lower=root_floor(g.template_mass,WIDTH,36),
                rows=len(rows),pairs=comb(len(rows),2),filler_pairs=comb(len(filler),2),
                fillers={str(w):str(g.weights[i]) for w,i in free.items()},renewal=profile)


def ordinary(doc, sides):
    g=Grammar(sides,doc['switches'],doc['variants'],doc['links'],doc['copies'])
    check(g.mass==int(doc['M']),'inherited code size')
    return g


def verify_family(g, obj):
    check(set(obj)=={'instructions','result'},'template document')
    report=family(g,obj['instructions'])
    check(report==obj['result'],'declared template result')
    return report


def verify_both(g):
    direct=verify_family(g,read(DATA/'direct.json'))
    g.direct_root=g.template_root
    g.direct_final=g.template_final
    g.direct_mass=g.template_mass
    g.direct_rows=g.template_rows
    g.direct_coeff=g.template_coeff
    check(g.direct_mass**700>g.mass**WIDTH,'comparison with the 700-letter placement')
    repeat=verify_family(g,read(DATA/'templates.json'))
    check(direct['fillers']==repeat['fillers'],'shared direct fillings')
    a,b=(int(repeat['renewal'][k]) for k in ('numerator','scale'))
    check(a**WIDTH>g.direct_mass*b**WIDTH,'comparison with the direct filling')
    check(scaled(g.direct_coeff,a,b)<a**WIDTH,'comparison of two recursions')
    return direct,repeat


if __name__=='__main__':
    from verify import unpack,verify
    d=read(DATA/'code.json.gz')
    base=verify(*unpack(d),d['M'],d['lower'],d['switches'],d['variants'],d['links'],d['copies'])
    g=ordinary(d,base['side_counts'])
    out=verify_both(g)
    print(json.dumps(out,indent=2))
