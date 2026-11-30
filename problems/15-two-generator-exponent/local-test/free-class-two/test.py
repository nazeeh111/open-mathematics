"""Universal class-two, exponent-four split kernel on one regular orbit."""
import json,sys
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from sylow import setup,I,mul,rank_two

def bits(v):
    while v:
        t=v&-v;yield t.bit_length()-1;v^=t
class Model:
    def __init__(self,size):
        hs,gens=setup(size);e=(0,I)
        grp=[e];ids={e:0}
        for g in grp:
            for s in gens:
                t=mul(g,s)
                if t not in ids:ids[t]=len(grp);grp.append(t)
        assert len(grp)==size
        self.size=size;self.grp=grp;self.ids=ids
        self.perms=[[ids[mul(g,x)] for x in grp] for g in grp]
        self.bad=[i for i,g in enumerate(grp) if (g[1]!=I or not rank_two(g[0]))
                  and mul(mul(g,g),mul(g,g))==e]
        self.goal=ids[I,I]
    def tensor(self,u,v):
        val=0
        for i in bits(u):val^=v<<(self.size*i)
        return val
    def product(self,a,b):
        v,t=a;w,u=b
        return v^w,t^u^self.tensor(v,w)
    def norm(self,q,typ,i,j=0):
        perm=self.perms[q];m=self.size
        if typ in ('square','comm'):
            r=0
            for _ in range(4):
                r^=1<<(i*m+(i if typ=='square' else j))
                if typ=='comm':r^=1<<(j*m+i)
                i=perm[i];j=perm[j]
            return 0,r
        v=t=0
        for _ in range(4):
            for a in ((i,) if typ=='single' else (i,j)):
                x=1<<a;t^=self.tensor(v,x);v^=x
            i=perm[i];j=perm[j]
        return v,t
    def central_rank(self):return self.size*(self.size+1)//2
    def target(self):return self.norm(self.goal,'single',0)
def path(size):return Path(__file__).with_name(f'witness-{size}.json')
def verify(m,data):
    vals=[]
    for tag,*args in data:
        if tag=='norm':
            q,kind,i,j=args; assert q in m.bad and kind in ('single','double','square','comm')
            v=m.norm(q,kind,i,j)
        elif tag=='comm':
            x,i=args;z=vals[x][0];v=(0,m.tensor(z,1<<i)^m.tensor(1<<i,z))
        elif tag=='squared':
            z=vals[args[0]][0];v=(0,m.tensor(z,z))
        else:
            assert tag=='product';v=m.product(*(vals[j] for j in args))
        vals.append(v)
    assert v==m.target()
    print('Verified exact normal subgroup membership:',len(data),'nodes',flush=True)
def run(m):
    vectors={};central={};nodes=[]
    def make(n):
        nodes.append(n);return len(nodes)-1
    def sift(x):
        v,t=x;used=[]
        while v and (p:=vectors.get(v&-v)) is not None:
            (w,s),j=p;used.append(j);t^=s^m.tensor(v,w);v^=w
        if not v:
            while t and (p:=central.get(t.bit_length())) is not None:
                s,j=p;used.append(j);t^=s
        return (v,t),used
    def insert(x,node):
        (v,t),used=sift(x)
        if not (v or t):return
        j=make(node)
        for k in used:j=make(('product',j,k))
        if not v:central[t.bit_length()]=t,j;return
        vectors[v&-v]=(v,t),j
        insert((0,m.tensor(v,v)),('squared',j))
        for i in range(m.size):
            insert((0,m.tensor(v,1<<i)^m.tensor(1<<i,v)),('comm',j,i))
    def check():
        r,used=sift(m.target())
        if any(r):return False
        j=used[0]
        for k in used[1:]:j=make(('product',j,k))
        keep={j};work=[j]
        while work:
            n=nodes[work.pop()]
            refs=[] if n[0]=='norm' else n[1:] if n[0]=='product' else n[1:2]
            for i in refs:
                if i not in keep:keep.add(i);work.append(i)
        order=sorted(keep);im={j:i for i,j in enumerate(order)};result=[]
        for j in order:
            node=list(nodes[j])
            if node[0]!='norm':node[1]=im[node[1]]
            if node[0]=='product':node[2]=im[node[2]]
            result.append(node)
        verify(m,result);path(m.size).write_text(json.dumps(result,separators=(',',':'))+'\n')
        return True
    for cnt,q in enumerate(m.bad,1):
        for i in range(m.size):
            for tag in ('single','square'):
                insert(m.norm(q,tag,i),('norm',q,tag,i,0))
            for j in range(i):
                for tag in ('double','comm'):
                    insert(m.norm(q,tag,j,i),('norm',q,tag,j,i))
        if check():return
        print(cnt,'/',len(m.bad), 'ranks',len(vectors),len(central),flush=True)
    print('SURVIVES exact complete test; quotient kernel log2 order',
          m.size+m.central_rank()-len(vectors)-len(central),flush=True)
if __name__=='__main__':
    m=Model(int(sys.argv[2]))
    if sys.argv[1]=='verify':verify(m,json.loads(path(m.size).read_text()))
    else:run(m)
