"""Independent patch grammar tests for the radius-two manuscript.

No project analysis modules are imported here. Interfaces are words naming
physical edges. A wheel is specified by listing those edges in cyclic order.
Mixed calls glue multisets by an indexing matrix that pairs the two active
ends of each common side, followed by path extension in arbitrary directions.
"""
import ast,itertools as it,re,sys
from pathlib import Path
from collections import Counter
from functools import lru_cache
from hashlib import sha256

path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]
assert __debug__
paper=(path/'radius-two.tex').read_text()
lean=(path/'radius-two/RadiusTwo.lean').read_text()
print("Manuscript",sha256(paper.encode()).hexdigest())
print("Lean",sha256(lean.encode()).hexdigest())


def name(pairs):
    return ''.join(sorted(''.join(sorted(map(str,e))) for e in pairs))


def pair(w):
    assert len(w)%2==0
    return list(zip(map(int,w[::2]),map(int,w[1::2])))


def alphabet(idx):
    return {'%d%d'%(i,j)for i,j in it.combinations(range(idx),2)}


def request(cyclic):
    found=alphabet(len(cyclic))
    for a,b,c,d in it.combinations(cyclic,4):
        found.add(name(((a,b),(c,d))))
        found.add(name(((a,d),(b,c))))
    return frozenset(found)


def sets(s):
    return frozenset(s.split())


def reflected(p):
    return frozenset(name([(a^1 if a<4 else 4,b^1 if b<4 else 4)
                           for a,b in pair(q)])for q in p)


tri=request([0,1,2])
X=request([0,2,3,1])
U=request([0,2,4,3,1])
wheel=request([0,1,2,3])
Z=sets("01 23 0123")|{""}
A=sets("02 03 12 13 0123")
L=sets("23 24 34 0123 0124 0134")
assert len(X)==8 and len(U)==20 and len(wheel)==8
masks=(Z,A,X)


def match(order,labels,words):
    active=[]
    for block,w in zip(labels,words):
        active.extend(([block[i],block[j]]for i,j in pair(w)))
    ends=Counter(x for t in active for x in t)
    if any(n!=(1 if p in order else 2)for p,n in ends.items()):return None
    # Splice all edges in a component from an arbitrary choice of one edge.
    out=[]
    while active:
        u,v=active.pop()
        for z in range(2):
            while u!=v and v not in order:
                i,=[i for i,t in enumerate(active)if v in t]
                e=active.pop(i)
                v=e[0] if e[1]==v else e[1]
            if u==v:return None # includes a parallel-edge cycle
            u,v=v,u
        out.append((order.index(u),order.index(v)))
    return name(out)


def glue(labels,bases):
    labels=tuple(labels)
    all=Counter(x for w in labels for x in w)
    order=tuple(sorted(k for k,v in all.items() if v==1))
    assert set(all.values())<={1,2}
    valid=[]
    for w in it.product(*bases):
        t=match(order,labels,w)
        if t is not None:valid.append((w,t))
    @lru_cache(None)
    def apply(*choices):
        return frozenset(t for w,t in valid if all_ok(w,choices))
    return apply


def all_ok(w,s):return all(x in y for x,y in zip(w,s))


# Paper labels and triangle incidences in §§3,4
ordinary=glue(['05267','5869','8193A','7A4'],[U,Z|X,U,tri])
bend=glue(['2564','0758','71836'],[wheel,Z|X,U])
small=glue(['2534','015'],[wheel,tri])(wheel,tri)
close=glue(['0758','71836','562'],[Z|X,U,tri])
serial=glue(['0425','4153'],[X,X])
end=glue(['0526','57684','7183'],[Z|X,U,Z|X])
mark=glue(['0156','562'],[X,tri])
leaf=glue(['234','01'],[tri,{'','01'}])(tri,frozenset({'','01'}))
one=glue(['015','235'],[tri,tri])(tri,tri)
assert leaf==L and one==A and mark(X,tri)==tri
assert all(serial(l,r)==X for l,r in ((X,A),(A,X),(X,X)))
assert '01' in serial(sets('03'),sets('12'))
assert '03' in serial(sets('01'),sets('03'))
assert '03' in serial(sets('03'),sets('23'))
assert '01' in close(Z,sets('0214'),tri)

# Check every entry of the three handwritten tables without depending on
# the lean gates. 0-4 are public sides, all other labels are temporary.
omits={'W':'01 0213 0214 0413 23 24 34','P':'02 14','Q':'0213 04 14 23',
       'R':'03 14','S':'23','T':'24'}
M={k:U-sets(w) for k,w in omits.items()}
M.update({k.lower():reflected(M[k]) for k in 'PRT'})
M['L']=L
assert all(reflected(M[k])==M[k]for k in 'LWQS')
rows={'L':'-WQ','W':'WP*','Q':'*T*','P':'*rr','p':'PT*','R':'rt*',
      'r':'PT*','S':'t**','T':'TP*','t':'S**'}
M['*']=U
for name0 in rows:
    assert '0123' in M[name0]
    if name0!='L':
        assert M[name0]&{'03','13'} and M[name0]&{'02','12'}
for i,j in it.product('WQPpRrSTt',repeat=2):
    for z in masks:assert ordinary(M[i],z,M[j],tri)==U
for k,row in rows.items():
    for j,out in enumerate(row):
        if out=='-':assert (k,j)==('L',0);continue
        left=ordinary(L,masks[j],M[k],tri)
        if k=='L' and j==1:left|=small
        if j==0 and k in 'PQ':left|=U
        assert M[out]<=left,(k,j,out,M[out]-left)
        if out in 'PQ':assert bend(wheel,masks[j],M[k])==U
        if out in 'pQ':
            assert k=='L'
            assert bend(wheel,masks[j],L)==U
print("Table 1, 10 named profiles. Table 2, 29 nonempty cells, 243 positive pairs.")
T3={'01':('0214','0214 14'),'0123':('0123','0123'),'02':('02 04','02 24'),
    '0213':('0213 0413','1324'),'03':('0234','0234'),'12':('12 14','0124'),
    '13':('1234','0134'),'23':('23 34','0324')}
used=0
for target,(left,right) in T3.items():
    for j,options in enumerate((left,right,right)):
        for w in options.split():
            assert target in close(masks[j],sets(w),tri),(j,target,w)
        for k in ('QPpRrSTt' if j==0 else 'WQPpRrSTt'):
            assert sets(options)&M[k]
            used+=1
assert close(X,L,tri)==X
print('Table 3, individual choices plus',used,'orientation/availability tests')

# Compare the geometrically derived templates in the paper against Lean.
# The abstract wheel in the paper is cyclic. Lean represents it as an X,
# thus cyclic indices 0,2,3,1. The expected orderings below are physical
# edges on each patch. Triangle labels permute freely; a reflected wheel
# may start at the opposite end.
def xx(x,a,b):return ['p'+a,'p'+b,x+a,x+b]
def yy(y,z,a,b):return ['p'+a,'p'+b,y+a,z+b,y+z]
abstract={
 'one':(['pa','pb','ra','rb'],[['pa','pb','ab'],['ra','rb','ab']]),
 'series':(xx('r','a','b'),[xx('r','a','c'),xx('r','c','b')]),
 'attach':(xx('r','a','b'),[xx('y','a','c'),yy('y','r','c','b'),['ra','ya','yr']]),
 'combine':(yy('y','z','a','b'),[yy('y','v','a','c'),xx('v','c','d'),
               yy('v','z','d','b'),['yz','yv','vz']]),
 'ear':(yy('y','z','a','b'),[['pa','pb','ab'],['ya','ab','yz','zb']]),
 'leftTurn':(yy('y','z','a','b'),[xx('w','a','d'),yy('w','z','d','b'),
               ['ya','wa','yz','wz']]),
 'rightTurn':(yy('y','z','a','b'),[xx('w','c','b'),yy('y','w','a','c'),
               ['zb','wb','yz','yw']]),
 'finalRed':(yy('y','z','a','b'),[xx('y','a','c'),yy('y','z','c','d'),
               xx('z','d','b')]),
 'marked':(['pa','pb','ab'],[xx('r','a','b'),['ra','rb','ab']])}
def worded(items):return ''.join(str(i)for i in items)

order=list(sorted(alphabet(5)))
for i,j,k,l in it.combinations(range(5),4):
    order.extend((worded(u)for u in ((i,j,k,l),(i,k,j,l),(i,l,j,k))))
order.append('')
decode={2**i:w for i,w in enumerate(order)}
def mask(words):return sum(1<<order.index(w) for w in words)
for symbol,words in [('emptyX',Z),('oneX',A),('allX',X),('triangle',tri),('leafY',L),('allY',U),
                     ('across',sets('02 03 04 12 13 14'))]:
    value=int(re.search(rf'def {symbol} : Nat := (\d+)',lean)[1])
    assert mask(words)==value
assert mask(alphabet(4))==183
for n,e in re.findall(r'\((\d+), (\[[\d \(\)\,]*\])\)',lean.split('def menu')[1].split('def emptyX')[0]):
    assert decode[int(n)]==name(ast.literal_eval(e))
gates={}
for k,(bound,groups)in abstract.items():
    lab=re.search(rf'def {k}Labels : Labels := ⟨([^\n]+)⟩',lean)
    labels=[v for v in ast.literal_eval('['+lab[1]+']')if v]
    assert len(labels)==len(groups)
    physical={n:i for i,n in enumerate(bound)}
    alias={}
    for names,raw in zip(groups,labels):
        assert len(names)==len(raw)
        for n,w in zip(names,raw):
            assert physical.setdefault(n,w)==w,(k,n,w)
            assert alias.setdefault(w,n)==n
    assert all(n<5 for n in range(len(bound)))
    cnt=Counter(x for names in groups for x in names)
    assert all(c==(1 if x in bound else 2)for x,c in cnt.items())
    assert max(alias)<=10
    body=lean.split('def '+k+' : List Gate := [')[1].split(']\ndef ')[0]
    entries=[]
    for line in re.findall(r'⟨([^⟩]+)⟩',body):
        nums=list(map(int,line.split(',')))
        assert len(nums)==5 and all(z==0 for z in nums[len(labels):4])
        inputs=[decode[z] for z in nums[:len(labels)]]
        goal=decode[nums[-1]]
        assert goal and match(range(len(bound)),labels,inputs)==goal
        entries.append((inputs,goal))
    gates[k]=entries
    print(k,len(entries),'checked gate rows on',len(physical)-len(bound),'internal edges')
assert sum(map(len,gates.values()))==410

def tr(k,*sets0):
    return frozenset(w for words,w in gates[k]if all_ok(words,sets0))

def orientation(v):
    i,m,l,r=v
    return i,reflected(m),reflected(r),reflected(l)

def transition(a,b,j):
    i,t,l,r=a
    k,x,y,z=b
    direct=ordinary(t,masks[j],x,tri)
    assert tr('combine',t,masks[j],x,tri)==direct
    if (i,j,k)==(0,1,0):
        assert small==tr('ear',tri,X)
        direct |= small
    if i+j==0:direct|=y
    if k+j==0:direct|=r
    L1=bend(wheel,masks[j],x) if i==0 else frozenset()
    R1=reflected(bend(wheel,masks[j],reflected(t))) if k==0 else frozenset()
    if not i:assert tr('leftTurn',masks[j],x,X)==L1
    if not k:assert tr('rightTurn',masks[j],t,X)==R1
    return min(2,i+j+k),direct,L1,R1

states=[(0,L,frozenset(),frozenset())]
productions=0
for i,q in enumerate(states):
    for w in states[:i+1]:
        for a,b in ([(q,w),(w,q)] if q!=w else [(q,w)]):
            for j in range(3):
                if a[0]+b[0]+j:
                    productions+=1
                    z=transition(a,b,j)
                    if z not in states:states.append(z)
assert len(states)==22 and productions==1451
records=set(tuple(map(int,row))for row in re.findall(r'\((\d+), ⟨(\d+), (\d+), (\d+)⟩\)',lean))
assert records=={(w,mask(v),mask(l),mask(r))for w,v,l,r in states}
assert all(orientation(s) in states for s in states)
marks=0
tails=0
for w,v,_,_ in states:
    for i in range(3):
        if i+w:
            assert close(masks[i],v,tri)==tr('attach',masks[i],v,tri)==masks[min(2,i+w)]
            marks+=1
        for j in range(3):
            if i+w+j:
                result=end(masks[i],v,masks[j])
                assert tr('finalRed',masks[i],v,masks[j])==result and mask(result)&126
                tails+=1
print('Closed states',len(states),'productions',productions,'X joins',marks,'red ends',tails)

# Parse the actual typeset rows and compare each symbol to the independently
# instantiated alphabets.  This binds the handwritten certificate to source.
def grid(key):
    chunk=paper.split(r'\label{'+key+'}')[1].split(r'\midrule')[1].split(r'\bottomrule')[0]
    return [[z.strip().replace('$','').replace(r'\LL','L').replace(r'\HH','0123')
             .replace(r'\VV','0213').replace(r'\mid','').replace(r'\mathrm ','')
             .replace(r'\ ',' ').replace('---','-') for z in s.split('&')]
            for s in chunk.split(r'\\')if s.strip()]

for k,v,which in grid('cert'):
    assert v.replace(',','')==omits[k],(v,omits[k])
    assert which=={'P':'left','Q':'both'}.get(k,'none')
assert len(grid('cert'))==6
assert {row[t]:''.join(row[t+1:t+4]) for row in grid('grow')for t in (0,4)}==rows
assert {k:(u.replace(' or ',' '),v.replace(' or ',' ')) for k,u,v in grid('close')}==T3
compact=''.join(paper.split())
for label in ('(0,4,2,5)', '(4,1,5,3)','(0,5,2,6,7)', '(5,8,6,9)',
              '(8,1,9,3,10)', '(7,10,4)', '(2,5,3,4)', '(0,1,5)',
              '(2,5,6,4)', '(0,7,5,8)', '(7,1,8,3,6)', '(5,6,2)'):
    assert label in compact,label
print("Manuscript cells, alternatives, omissions, guarantees and port lists match.")
