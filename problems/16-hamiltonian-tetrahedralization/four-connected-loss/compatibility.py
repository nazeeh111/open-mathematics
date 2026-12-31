"""Independent finite compatibility and suppression checks on the supplied labels.

Uses the author's determinant oracle but makes no hypothesis about reaching
a compatible tetrahedron by a sequence of flips.
"""
from itertools import combinations, product
from collections import Counter, defaultdict
from construction import Example


class Combinatorial:
    def __init__(self,E):
        self.E=E
        self.n=len(E.Z)
        self.V=tuple(range(self.n))
        self.idx=E.Z.index
        self.orientation=E.Z.orientation

    def crosses(self,e,f):
        """Test piercing by two segment-plane signs and the three edge signs."""
        x,y=e
        a,b,c=f
        if len({x,y,a,b,c})<5:
            return False
        o=self.orientation
        if o(a,b,c,x)*o(a,b,c,y)>=0:
            return False
        s=o(x,y,a,b)
        return s!=0 and s==o(x,y,b,c)==o(x,y,c,a)

    def blocks(self):
        """Compute all tetrahedra compatible with each retained payment block.

        With vertices extreme and no four coplanar, any improper intersection
        has a circuit on disjoint supports. Such a circuit is a segment
        piercing a triangle. We explicitly forbid all those pairs, without
        assuming that the other candidate cells extend to complete meshes.
        """
        E=self.E
        z=E.Z
        a,c,p,d,r=z.a,z.c,z.p,z.d,z.r
        Y=E.Y
        F=lambda *s:tuple(sorted(s))
        for j,block in E.blocks.items():
            walls={f for S in block for f in combinations(S,3)}
            sides={f for S in block for f in combinations(S,2)}
            edges={e for e in combinations(self.V,2) if not any(self.crosses(e,f) for f in walls)}
            faces={f for f in combinations(self.V,3)
                   if all(e in edges for e in combinations(f,2))
                   and not any(self.crosses(e,f) for e in sides)}
            stars=defaultdict(set)
            candidates=set()
            for t in combinations(self.V,4):
                if all(f in faces for f in combinations(t,3)):
                    candidates.add(t)
                    for s in t:
                        stars[s].add(t)
            assert set(E.Q0)|{E.X,Y}<=candidates
            for v,i in self.idx.items():
                if j-2<=i<=j+3 and v>=len(z.base):
                    assert stars[v]<=block,(v,stars[v]-block)
            erase=set(E.rung[j]+E.horiz[j-1]+E.horiz[j+2])
            assert len(erase)==19
            remains=candidates-erase
            levels={t:min((self.idx[v] for v in t if v in self.idx),default=E.m) for t in remains}
            assert {t for t in remains if levels[t]==E.m}=={Y}
            owners=defaultdict(list)
            for t in remains:
                for f in combinations(t,3):
                    x,=set(t)-set(f)
                    owners[f].append((t,self.orientation(*f,x)))
            print('block',j,'candidate cells',len(candidates),'crossing sets',end=' ')
            for i in range(j-1,j+3):
                X=F(p,a,c,r[i])
                T=E.T[i-1:i+1]
                W=E.W[i-1:i+1]
                U=[F(p,a,r[h],r[h+1]) for h in (i-1,i)]
                D=[F(p,c,r[h],r[h+1]) for h in (i-1,i)]
                assert stars[r[i]]-block==set(T+U+D+[X]),(i,stars[r[i]]-block)
                possible={}
                for f,lst in owners.items():
                    for (t,sg),(v,sd) in combinations(lst,2):
                        if sg==sd or ((levels[t]<i)==(levels[v]<i)):
                            continue
                        possible.setdefault(f,set()).add(frozenset((t,v)))
                assert set(possible)=={F(a,c,p),F(a,c,r[i]),F(c,d,r[i]),F(p,a,r[i]),F(p,c,r[i])},(i,possible)
                assert possible[F(c,d,r[i])]=={frozenset(W)}
                assert all(Y in pair for pair in possible[F(a,c,p)])
                for row in (T,U,D):
                    f=F(*(set(row[0])&set(row[1])))
                    assert {pair for pair in possible[f] if X not in pair}=={frozenset(row)},(f,possible[f])
                # None of the alternate pairs can use the wrong side of the
                # axial face if the target already has the prescribed edge.
                for t,_ in owners[F(a,c,p)]:
                    if t==Y or t==X:
                        continue
                    x,=set(t)-{a,c,p}
                    if self.idx[x]<i:
                        assert self.crosses((p,r[i]),(a,c,x))
                    else:
                        assert self.crosses((p,x),(a,c,r[i]))
                print(len(possible),end=' ')
            print()

def suppression():
    edges=[(i,i+1) for i in range(7)]+[(0,7),(2,6),(0,8),(7,9),(5,10)]
    outputs=[]
    for mask in range(1<<len(edges)):
        taken=[e for j,e in enumerate(edges) if mask>>j&1]
        deg=Counter(v for e in taken for v in e)
        if any(deg[i]!=2 for i in range(8)):
            continue
        exposed=[i for i in range(8,11) if deg[i]]
        if len(exposed)!=2:
            continue
        chain=[exposed[0]]
        while len(chain)<10:
            nexts=[v for e in taken if chain[-1] in e for v in e if v not in chain]
            if len(nexts)!=1:
                break
            chain.extend(nexts)
        if len(chain)==10:
            outputs.append(chain)
    assert outputs==[[8,0,1,2,3,4,5,6,7,9]],outputs
    states=[]
    rows=list(product(range(2),repeat=3))
    for l,r in product(rows,repeat=2):
        if not (sum(l)%2 and sum(r)%2):
            continue
        for top,bottom,special in product(range(2),repeat=3):
            vert=(top+special,top+bottom,bottom+special)
            if all(x+y+z==2 for x,y,z in zip(l,r,vert)):
                states.append((l,r,special))
    middle=(0,1,0)
    assert all(((middle in (l,r))==bool(central)) for l,r,central in states)
    print('eight-cell traversals',len(outputs),'odd left/right column states',len(states))


if __name__=='__main__':
    suppression()
    small=Example(0)
    Combinatorial(small).blocks()
