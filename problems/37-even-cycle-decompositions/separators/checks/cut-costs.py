"""Independent finite arithmetic check for cutbound.tex.
Costs in twentieths, orders doubled. Groups are overapproximated:
we impose necessary bounds and never assume that their graph exists.
Run with Python 3.10 or later and the standard library.
"""
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt
from typing import NamedTuple


def old(s,g):
    if s<=2: return s*(s-1)//2
    bound = min(2*s-4,s*s//4)
    return min(bound,isqrt(s*s*(s-1))//2) if g else bound


def inspect_small():
    print("Subgraph bounds, s=4..12", [old(s,True) for s in range(4,13)])
    assert all(old(s,True) <= 2*s-5-(6<=s<=9) for s in range(4,13))
    assert 27*4*3*3//2 > comb(27,2)
    # No single incidence or girth assumptions beyond the indicated checks.
    for n in (4,5):
        k=2*n-3
        minimum=10
        count=0
        for edges in combinations(list(combinations(range(n),2)),k):
            count+=1
            minimum=min(minimum,sum(all(e in edges for e in combinations(tri,2))
                                     for tri in combinations(range(n),3)))
        print("tight induced graph",n,count,"minimum triangles",minimum)
        assert minimum>=2
    # Count marks, edges and ends of old paths of length two together.
    def admissible(s,k,d=4):
        e=2*s-d//2-k
        return 3*k<=2*s and 2*k*s+4*e*e<=s*s*(s-1)
    minima=[min(s for s in range(4,18) if admissible(s,k)) for k in (2,3,4)]
    print("strengthened shore minima for 2,3,4 marks",minima)
    assert minima==[13,12,9]
    assert not any(admissible(s,k,d) and admissible(21-s,l,d)
                   for d in (0,2,4) for s in range(4,11)
                   for k in range(2,5) for l in range(2,7-k))
    # Ignore mark constraints except that each object costs >=1 (or >=2
    # for girth). Cap the other objects' potential at 2 and order below at
    # 3/2. A type (5,0,3) object has gain 4 and order 13/2.
    for g,m in [(False,m) for m in (19,21,23)]+[(True,21)]:
        choices=[(n,p) for n in range(1,4+int(not g)) for p in range(n+1)
                 if 4*p+2*(n-p)>=35-m and 13*p+3*(n-p)<=2*m]
        print("Delta >=3: girth",g,"m",m,"possible (objects, large gains)",choices)
        assert choices==([] if g or m==19 else [(4,3)] if m==21 else [(3,3),(4,2),(4,3)])


class Item(NamedTuple):
    name: str
    order: int
    cost: int
    cross: int
    marks: int
    triangles: int


def least_marks(s,e,lam,g,m):
    # Minimum possible marks, or 99 if impossible. Only a lower bound is
    # required, so we relax metric and degree constraints at larger sizes.
    if e>comb(s,2) or (s>=2 and e>2*s-3): return 99
    if g and s in (4,5) and e>=2*s-3: return 99
    if e<=old(s,g): return 0
    cap=min(6 if g else 4,(2*s//3 if g or m==23 else s))
    for k in range(1,cap+1):
        if lam:
            if e-k<=old(s,g): return k
            continue
        # All marks in an induced component form a cut.
        for a in range(1,1+s//2):
            b=s-a
            if k>min(2*a,a*b): continue
            # Opposite vertices of degree two in marks cannot be
            # adjacent in the square reduction. All vertices on a side
            # with 2s mark incidences are saturated.
            lo=0 if not g and k==2*a else old(a,g)
            hi=0 if not g and k==2*b else old(b,g)
            if e<=k+lo+hi: return k
    return 99


def candidate_groups(g,m,t,watch_visits=False,odd_rank=True,triangle_limit=True):
    rem=(6 if g else 4)-2*t
    # The four-set exception, if present, needs 3 of 4 marks.
    budget=20*(m+2*t-21)+8*int(not g and m<23 and t==0)
    max_order=2*m-3*t
    def fits(item):
        return (item.cost<=budget and item.order<=max_order and item.marks<=rem
                and (g or m!=23 or not triangle_limit or item.triangles+t<=1))
    def components(single,lam,gamma):
        for s in range(4 if single else 1, m-1):
            for b in range(0 if single else 4,2*s+3,2):
                if single and b<=2 and odd_rank and (s-lam)%2==0: continue
                paired=2*s-b//2
                for L in range(max_order-2*s+1 if paired else 1):
                    if s>=2 and b+2*L<6: continue
                    q=20*(s+4*L-14)+63*b if s>1 else (20 if gamma else 48)
                    if q+140*(lam+gamma-1)>budget: break
                    e=max(0,paired-L)
                    k=least_marks(s,e,lam,g,m)
                    tri=int(s==3 and e==3)
                    if watch_visits and (s,b,L)==(2,4,1):
                        # One direct edge and one visit give a triangle.
                        k=2 if g or not lam else 1
                        tri=1
                    if k>rem: continue
                    yield Item(str((s,b,L)),2*s+L,q,b,k,tri if not lam else 0),s
    out=[]
    for lam in (0,1):
        for x,s in components(True,lam,0):
            cand=x._replace(name=x.name+"L"+str(lam),cost=x.cost+140*(lam-1))
            if fits(cand): out.append(cand)
    # gamma+lambda>=2 adds at least 7, and all component q are positive.
    for lam,gamma in ((0,0),(1,0),(0,1)):
        co=list(components(False,lam,gamma))
        def add(start,item,total_s,n):
            if n>=2 and total_s>=4: out.append(item)
            for i in range(start,len(co)):
                x,s=co[i]
                new=Item(item.name+x.name,*(a+b for a,b in zip(item[1:],x[1:])))
                if fits(new): add(i,new,total_s+s,n+1)
        add(0,Item("M"+str(lam)+str(gamma),0,140*(lam+gamma-1),0,0,0),0,0)
    for j in range(4,max_order+1):
        cand=Item("Q"+str(j),j,20*(4*j-14),0,int(g and j==4),0)
        if fits(cand): out.append(cand)
    return out


def assemble(g,m,t,items,match=True,triangle_limit=True):
    # No lower bound on cross visits or realizability of pairings imposed.
    # The largest incident count merely has to be matched elsewhere.
    budget=20*(m+2*t-21)
    rem=(6 if g else 4)-2*t
    order=2*m-3*t
    items=sorted(items,key=lambda x:x.cost)
    answers=[]
    def rec(start,parts,total,cost,marks,tri,cross,largest):
        left=order-total
        if (left==0 or cross) and (not match or 2*largest<=cross) and cost+10*left<=budget:
            answers.append(tuple(parts)+(("X"+str(left),) if left else ()))
        for i in range(start,len(items)):
            x=items[i]
            if x.order+total>order or x.marks+marks>rem: continue
            if x.cost+cost>budget and x.cost>=0: break
            if not g and m==23 and triangle_limit and tri+x.triangles+t>1: continue
            rec(i,parts+[x.name],total+x.order,cost+x.cost,marks+x.marks,
                tri+x.triangles,cross+x.cross,max(largest,x.cross))
    rec(0,[],0,0,0,0,0,0)
    return answers


def cases():
    print("Costs below in twentieths. L after a component denotes lambda.")
    for g,m in [(False,m) for m in (19,21,23)]+[(True,21)]:
        for t in range(4 if g else (3 if m<23 else 2)):
            items=candidate_groups(g,m,t)
            if not g and m<=21:
                items=[x for x in items if x.name not in ("(4, 0, 3)L1","(6, 0, 3)L1")]
            print("girth",g,"m",m,"t",t,"groups",len(items),
                  "min cross",min((x.cost for x in items if x.cross),default=None))
            valid=assemble(g,m,t,items)
            for row in valid: print("  ",row)
            if g:
                assert not valid
                print("  ignoring cross incidence matching",len(assemble(g,m,t,items,False)))
                if t>=2:
                    assert all(x.cost>=80 and not x.cost%40 for x in items
                               if not x.cross and not x.name.startswith("Q"))
                    assert not any(2*s+L==42-3*t and s+4*L+7*lam<=21+2*t
                                   for s in range(4,20) for lam in (0,1)
                                   for L in range(4-lam,43))
            else:
                assert len(valid)=={(21,0):1,(23,0):2,(23,1):4,(19,2):2,(21,2):4}.get((m,t),0)
                if t==2:
                    print("  without A", [row for row in valid if "(5, 0, 4)L0" not in row])


def cheap_cross_bound():
    # Only use b+2L>=8 at s>=4,lambda=0, the usual >=6 otherwise,
    # odd rank for b=2, and q. No mark, pairing or visit constraints.
    singles=[]
    for s in range(2,20):
        for b in range(2,2*s+3,2):
            for L in range(43-2*s):
                if b+2*L<6: continue
                q=20*(s+4*L-14)+63*b
                if b>=4:
                    if s<=3: assert q>=16*(2*s+L)
                    if s>=4 and b+2*L>=8: assert q>=212
                if s<4: continue
                for lam in (0,1):
                    if b+2*L<8-2*lam or (b==2 and (s-lam)%2==0): continue
                    if q+140*(lam-1)<80:
                        singles.append((s,b,L,lam))
    print("cheap single cross groups before restricting marks",singles)
    assert sorted(singles)==[(4,4,2,0),(5,2,3,0)]


if __name__=="__main__":
    if not __debug__:raise ValueError("run without -O")
    inspect_small()
    cheap_cross_bound()
    cases()
