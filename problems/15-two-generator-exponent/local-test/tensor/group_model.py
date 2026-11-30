"""Search for an explicit normal-closure dependence among bad word powers.

All nodes denote actual elements of the truncated tensor algebra group.
Only normal group operations are used. A successful elimination emits a
straight-line certificate that can be replayed without subgroup algorithms.
"""
import json,sys
from collections import deque
from pathlib import Path
from random import Random
from compact import collect
from verify_group import replay
from test import times,grade,fourth,MUL,I,table,rank_two,off,width
second='--second' in sys.argv
target_matrix=129 if second else I
FILE=Path(__file__).with_name('group-witness-second.compact.json' if second else 'group-witness.compact.json')
def mult(x,y):return x^y^times(x,y)
def inv(x):
    x2=times(x,x)
    return x^x2^times(x2,x)^times(x2,x2)
def sq(x):return times(x,x)
def comm(x,y):return mult(mult(mult(inv(x),inv(y)),x),y)
def action(h,u):
    # Applied only to base words in the initial generators, where it is
    # simpler to transform the individual degree-one letters before multiplying.
    return table[h][u]
def word(letters,h):
    u=0
    for a in letters:u=mult(u,action(h,a))
    return u
def actual_power(letters,h):
    u=word(letters,I)
    if h==I:return fourth(u)
    assert table[h][h]==I
    return sq(mult(u,word(letters,h)))
def setup(binary):
    hs=[h for h in range(256) if (MUL[h&3][h>>6]^MUL[h>>2&3][h>>4&3])==1]
    if '--d10' in sys.argv:
        t=47
        invh=next(h for h in hs if h!=I and table[h][h]==I and table[table[h][t]][h]==next(k for k in hs if table[k][t]==I))
        subgroup=[I]
        for h in subgroup:
            for g in (t,invh):
                hg=table[h][g]
                if hg not in subgroup:subgroup.append(hg)
        assert len(subgroup)==10;hs=subgroup
    elif binary:hs=[h for h in hs if not h&170]
    return hs,[h for h in hs if table[h][h]==I]
def val(node,values):
    t,*a=node
    if t=='bad':
        w,h=a;v=0
        for k in w:v^=k;assert rank_two(k) and (MUL[k&3][k>>6]^MUL[k>>2&3][k>>4&3])==1
        assert h!=I or not rank_two(v)
        return actual_power(w,h)
    if t=='conjcomm':
        p,k=a;assert (MUL[k&3][k>>6]^MUL[k>>2&3][k>>4&3])==1
        return comm(values[p],k)
    if t=='square':return sq(values[a[0]])
    if t=='product':return mult(values[a[0]],values[a[1]])
    raise ValueError(node)
def verify(nodes):
    vals=[]
    for node in nodes:vals.append(val(node,vals))
    assert vals[-1]==fourth(target_matrix)
    print('Raw normal-closure word replay passed:',len(nodes),'nodes',flush=True)
def run(binary):
    hs,invol=setup(binary);generator_letters=hs
    rng=Random(2049)
    basis={};nodes=[];todo=deque()
    def node(x):
        nodes.append(x);return len(nodes)-1
    def reduce(x):
        trace=[]
        while x and (p:=basis.get(x&-x)) is not None:
            y,j=p;trace.append(j);x=(x^y) if x&-x >= (1<<off[3]) else mult(x,y)
        return x,trace
    def push(x,label):
        if not x:return
        r,trace=reduce(x)
        if not r:return
        j=node(label)
        for i in trace:j=node(('product',j,i))
        basis[r&-r]=r,j
        if grade(r,2) or grade(r,3):
            if grade(r,2):todo.append((sq(r),('square',j)))
            for a in generator_letters:todo.append((comm(r,a),('conjcomm',j,a)))
    def witness():
        r,trace=reduce(fourth(target_matrix))
        if r:return False
        # target * piv_1 * ... * piv_n = 1. Since the target has order 2,
        # piv_1 * ... * piv_n is already the target.
        j=trace[0]
        for i in trace[1:]:j=node(('product',j,i))
        visit={j};stack=[j]
        while stack:
            k=stack.pop();q=nodes[k]
            refs=[] if q[0]=='bad' else q[1:3] if q[0]=='product' else q[1:2]
            for i in refs:
                if i not in visit:visit.add(i);stack.append(i)
        kept=sorted(visit);idx={k:i for i,k in enumerate(kept)};data=[]
        for k in kept:
            q=list(nodes[k])
            if q[0]!='bad':q[1]=idx[q[1]]
            if q[0]=='product':q[2]=idx[q[2]]
            data.append(q)
        verify(data)
        compact=collect(data,target_matrix)
        out=json.dumps(compact,separators=(',',':'))+'\n'
        FILE.write_text(out);replay(FILE)
        return True
    for k in range(200001):
        w=[rng.choice(hs) for _ in range(rng.randint(1,16))]
        h=rng.choice(invol);v=0
        for i in w:v^=i
        if h==I and rank_two(v):continue
        push(actual_power(w,h),('bad',w,h))
        while todo:
            x,inside=todo.popleft();push(x,inside)
        if k%100==0:
            if witness():return
            if k%2000==0:print('samples',k,'pivots',len(basis),'nodes',len(nodes),flush=True)
        if k%2000==0 and k>=10000 and binary:break
    print('Inconclusive sample, pivots',len(basis),'binary',binary,flush=True)
if __name__=='__main__':
    if sys.argv[1]=='verify':replay(FILE)
    else:run(not second and '--full' not in sys.argv)
