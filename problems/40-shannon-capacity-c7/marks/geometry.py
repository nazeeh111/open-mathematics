"""Rebuild the marked and unmarked 150-letter blocks as binary expressions.

All ordinary separation proofs descend to physical seed comparisons,
disjoint sides of one book, or avoidance of the pure even product.
A mark only certifies avoidance of the even product in the Q role.
Opposite roles give a separate conditional witness at the outer level.
"""
from raw import (check,plus,times,UNIT,mass,SEED,physical,product,combinations,cache,
                 Counter,defaultdict,comb)

SLOTS=(7,13,10)
BASE='BNADOHV'
FRAME={'B':('BB','HD','VA','DV','AH'),'H':('HN','NV'),'V':('VN','NH'),'O':('NO','ON')}
MIRROR=dict(zip(BASE+'XY','BNDAOVHYX',strict=True))


class Grammar:
    def __init__(self,sides):
        self.sides=sides
        self.ops=[]
        self.width=[]
        self.parity=[]
        self.value=[]
        self.keys={}
        self.gap=cache(self._gap)
        self.nodes=[]
        self.ordinary=set()
        self.desc=[]
        self.frames=[]
        self.tests=0

    def _record(self,op,d,p,poly):
        check(d>0 and poly and min(poly)>=0 and max(poly)<=d,'piece width')
        if op not in self.keys:
            self.keys[op]=len(self.ops)
            self.width.append(d)
            self.parity.append(p)
            self.value.append(poly)
            self.ops.append(op)
        i=self.keys[op]
        check((d,p,poly)==(self.width[i],self.parity[i],self.value[i]),'node ambiguity')
        return i

    def free(self,k):
        return self._record(('*',k),k,None,UNIT)

    @cache
    def pair(self,x,y):
        if x is None or y is None:return None
        a,b=self.parity[x],self.parity[y]
        parity=None if None in (a,b) else a^b
        return self._record(('x',x,y),self.width[x]+self.width[y],parity,
                            times(self.value[x],self.value[y]))

    def join(self,seq):
        u=tuple(v for v in seq if v is not None)
        if not u:return None
        if len(u)==1:return u[0]
        key=('+',*u)
        if key in self.keys:return self.keys[key]
        check(len({self.width[v] for v in u})==1,'union width')
        for i,j in combinations(u,2):
            check(self.gap(i,j),f'unseparated alternatives {i} {j}')
            self.tests+=1
        tags={self.parity[v] for v in u}
        return self._record(key,self.width[u[0]],tags.pop() if len(tags)==1 else None,
                            plus(self.value[v] for v in u))

    def _gap(self,x,y):
        if x==y or self.width[x]!=self.width[y]:return False
        if x>y:return self.gap(y,x)
        a,*s=self.ops[x]
        b,*t=self.ops[y]
        if {self.parity[x],self.parity[y]}=={0,1}:return True
        if a in ('Q','markQ') and self.parity[y]==0:return True
        if b in ('Q','markQ') and self.parity[x]==0:return True
        if a=='+':return all(self.gap(i,y) for i in s)
        if b=='+':return all(self.gap(x,i) for i in t)
        if a==b=='x':
            return self.width[s[0]]==self.width[t[0]] and any(
                self.gap(i,j) for i,j in zip(s,t,strict=True))
        if a==b=='seed':
            return not (physical(SEED[s[0]])[1] & physical(SEED[t[0]])[0])
        return {a,b}=={'P','Q'} and s==t

    def side(self,i,mode,role):
        left=self.nodes[i]
        k=self.width[left['N']]
        if mode=='own':return self.join([left['A'],left['D']]) if role else left['N']
        if mode=='zero':return None if role else self.free(k)
        check(mode=='flat' and i in self.ordinary and k in self.sides,'side argument')
        return self._record(('PQ'[role],k),k,None,self.sides[k][role])

    def construct(self,program):
        for i,(op,*args) in enumerate(program):
            check(i==len(self.nodes),'node order')
            if op=='b':
                check(i==0 and not args,'seed node')
                y={t:self._record(('seed',j),1,{1:0,2:1,3:1}.get(j),{1:len(SEED[j])})
                   for j,t in enumerate(BASE)}
                y.update(X=self.join([y['N'],y['D']]),Y=self.join([y['N'],y['A']]))
                self.ordinary.add(i)
                frame=()
            elif op=='f':
                j,=args
                check(0<=j<i,'reflection')
                y={a:self.nodes[j][b] for a,b in MIRROR.items()}
                frame=('f',self.frames[j])
                if j in self.ordinary:self.ordinary.add(i)
            else:
                check(op in ('p','h'),'binary instruction')
                l,r=args[:2]
                m,h,v=args[2:] if op=='h' else (l,'own','own')
                check(all(0<=k<i for k in (l,r,m)) and self.frames[l]==self.frames[m],
                      'frame and order')
                args=[l,r,m,h,v]
                a,b,c=[self.nodes[k] for k in (l,r,m)]
                check(all(a[t]==c[t] for t in FRAME),'fixed subfamilies')
                frame=(l,r)
                y={t:self.join(self.pair(a[u],b[z]) for u,z in rules)
                   for t,rules in FRAME.items()}
                for t in 'NADXY':
                    ps=[self.pair(c[t],b['N'])]
                    if t in 'NAXY':
                        ps.append(self.pair(self.side(l,'zero' if t=='Y' else h,
                                                       int(t in 'NX')),b['D']))
                    if t in 'NDXY':
                        ps.append(self.pair(self.side(l,'zero' if t=='X' else v,
                                                       int(t in 'NY')),b['A']))
                    y[t]=self.join(ps)
                if op=='p' and {l,r}<=self.ordinary:self.ordinary.add(i)
            check(len(set(self.width[u] for u in y.values()))==1,'unmatched widths')
            for t,z in 'BO BH BV NA ND NO NH NV AD AH DV XA XV YD YH'.split():
                check(self.gap(y[t],y[z]),f'system comparison {i} {t} {z}')
            if i in self.ordinary:
                check([self.parity[y[t]] for t in 'NAD']==[0,1,1],'ordinary tags')
            self.frames.append(frame)
            self.desc.append((op,*args))
            self.nodes.append(y)

    @cache
    def layers(self,i,other):
        """Partition N, the specified odd part and their common relaxation.

        Each piece records the closed expression and, when applicable, the
        expression with a mark, together with its width and role.
        """
        op,*args=self.desc[i]
        if op=='b':
            n=(self.nodes[i]['N'],None)
            d=(self.nodes[i][other],None)
            return [([n],[d],[n,d])]
        if op=='f':return self.layers(args[0],MIRROR[other])
        l,r,m,h,v=args
        same,opp=(h,v) if other=='D' else (v,h)
        def extend(a,t):
            x,z=a
            return self.pair(x,t),None if z is None else (self.pair(z[0],t),*z[1:])
        def branch(mode,role,z):
            x=self.side(l,mode,role)
            if x is None:return []
            k=self.width[x]
            active=mode!='zero' and l in self.ordinary and 1<=k<=9
            variant=None
            if active:
                u=self._record(('mark'+'PQ'[role],k),k,None,UNIT)
                variant=(u,k,role)
            return [extend((x,variant),self.nodes[r][z])]
        a=[tuple([extend(p,self.nodes[r]['N']) for p in cell] for cell in triple)
           for triple in self.layers(m,other)]
        t=branch(same,1,other)
        a[0][0].extend(t)
        a[0][2].extend(t)
        z=MIRROR[other]
        a.append((branch(opp,1,z),branch(opp,0,z),branch('zero',0,z)))
        for j,tag in enumerate(('N',other,'X' if other=='D' else 'Y')):
            allparts=[u for triple in a for u,_ in triple[j]]
            check(plus(self.value[u] for u in allparts)==self.value[self.nodes[i][tag]],
                  'partition value')
            check(all(self.gap(p,q) for p,q in combinations(allparts,2)),'partition pairs')
        return a

    def pieces(self,j,spec):
        i,t=spec
        if i==-1:
            check(t=='B','free symbol')
            return [(self.free(SLOTS[j]),None)]
        check(0<=i<len(self.nodes) and self.width[self.nodes[i][t]]==SLOTS[j],'token position')
        if t in FRAME:return [(self.nodes[i][t],None)]
        a='A' if t in 'AY' else 'D'
        c=0 if t=='N' else 1 if t in 'AD' else 2
        return [p for triple in self.layers(i,a) for p in triple[c]]

    def expand(self,cell,orders=None):
        if len(cell)==1:
            yield from product(*(self.pieces(j,s) for j,s in enumerate(cell[0])))
            return
        u,v=cell
        j=next(j for j in (0,1) if u[j][1]=='X')
        check(u[1-j]==v[1-j] and u[j][0]==v[j][0] and u[2][0]==v[2][0]
              and v[j][1]+u[2][1]+v[2][1]=='DDX','two signatures')
        def weights(triple):
            return [sum(mass(self.value[x],self.width[x]) for x,_ in seq) for seq in triple]
        p=self.layers(u[j][0],'D')
        q=self.layers(v[2][0],'D')
        for i,(a,b) in enumerate(product(p,q)):
            n,d,x=weights(a)
            m,e,y=weights(b)
            first=(x-n)*e>=d*(y-m)
            if orders is not None and i in orders:first=not first
            for left,right in ([(2,1),(1,0)] if first else [(0,1),(1,2)]):
                fixed=self.pieces(1-j,u[1-j])
                for common,one,two in product(fixed,a[left],b[right]):
                    yield (common,one,two) if j else (one,common,two)


def form(g,layout,reverse=None):
    out=[]
    for i,cell in enumerate(layout['cells']):
        terms=list(g.expand(cell,reverse.get(i) if reverse else None))
        slots=[tuple(j-1 for j in r[:-1]) for r in layout['marks'][i] for _ in range(r[-1])]
        out.append(list(zip(terms,slots,strict=True)))
    return out


def decode(entry,active):
    terms,order=entry
    row=[i for i,z in terms]
    tags=[]
    if active:
        check(len(set(order))==len(order)<=2 and all(0<=j<3 for j in order),'mark order')
        for j in order:
            check(terms[j][1] is not None,'unsupported mark')
            row[j],k,role=terms[j][1]
            tags.append((j,k,role))
    return tuple(row),tuple(tags)


def extract(g,pieces,groups,active,validate=True):
    # Pool only the alternatives with the same ordered mark widths and roles.
    polynomials=[]
    seq=[]
    members=[]
    bits=[]
    for i,group in enumerate(groups):
        start=len(seq)
        p=defaultdict(Counter)
        for c in group:
            for entry in pieces[c]:
                row,tags=decode(entry,active)
                check(tuple(g.width[k] for k in row)==SLOTS,'three lengths')
                seq.append((row,tags))
                members.append(i)
                p[tuple(item[1:] for item in tags)].update(times(*(g.value[k] for k in row)))
        polynomials.append({k:dict(x) for k,x in p.items()})
        bits.append((1<<len(seq))-(1<<start))
    if not validate:return polynomials
    # Sieve unordered pairs by grouping products with a common starting
    # sequence of tags. A second witness is legal only after equal first tags.
    cols=[defaultdict(int) for _ in range(3)]
    prefixes=defaultdict(int)
    for i,(row,tags) in enumerate(seq):
        for j,k in enumerate(row):cols[j][k]|=1<<i
        for k in range(len(tags)):prefixes[tags[:k+1]]|=1<<i
    clear=[{x:sum(m for y,m in col.items() if g.gap(x,y)) for x in col} for col in cols]
    check(all(g.gap(x,y)==g.gap(y,x) for col in cols for x in col for y in col),'symmetry')
    graph=[[True]*len(groups) for _ in groups]
    counts=Counter()
    for i,(row,tags) in enumerate(seq):
        pending=(1<<i)-1
        for j,x in enumerate(row):
            past=pending
            pending&=~clear[j][x]
            counts[j]+=(past^pending).bit_count()
        for j,(slot,w,e) in enumerate(tags):
            past=pending
            pending&=~prefixes[tags[:j]+((slot,w,1-e),)]
            counts[3+j]+=(past^pending).bit_count()
        a=members[i]
        for b,v in enumerate(bits):
            hits=pending&v
            if hits:
                check(a!=b,f'clash within block {a}: {i} {hits.bit_length()-1}')
                graph[a][b]=graph[b][a]=False
                counts[5]+=hits.bit_count()
    check(sum(counts.values())==comb(len(seq),2),'number of pairs')
    print('marked' if active else 'plain','rows',len(seq),'tags',Counter(len(q) for r,q in seq),
          'pairs',list(map(counts.__getitem__,range(6))),'edges',
          [str(i)+str(j) for i,j in combinations(range(len(graph)),2) if graph[i][j]],flush=True)
    return polynomials,graph


def certify(g,layout,entries):
    data,marked=extract(g,entries,layout['blocks'],True)
    old,plain=extract(g,entries,layout['blocks'],False)
    outer=layout['rows']
    for graph in (marked,plain):
        for (a,b),(x,y) in combinations(outer,2):
            check(marked[a][x] or graph[b][y],'two-block comparison')
    print('grammar',len(g.ops),'nodes',g.tests,'internal pairs',flush=True)
    return data,[v[()] for v in old]
