"""Close sampled even relations under actual regular-module symmetries."""
from local_substitution import run,packed
from test import Covers,C,I,mul
from sylow import table,MUL
from itertools import combinations
from pathlib import Path

def reduced(x,b):
    while x and (v:=b.get(x.bit_length())) is not None:x^=v
    return x
def main():
    sub,target=run();c=Covers();rows=list(sub.values());orig=len(rows)
    c.lib.action82.argtypes=[C.POINTER(C.c_uint64),C.POINTER(C.c_uint64),C.POINTER(C.c_uint64)]
    S=[s for s in range(256) if (MUL[s&3][s>>6]^MUL[s>>2&3][s>>4&3])==1]
    inv={s:next(h for h in S if table[s][h]==I) for s in S}
    def frob(a):return sum(MUL[(a>>k)&3][(a>>k)&3]<<k for k in (0,2,4,6))
    fun={}
    for i,s in enumerate([69,45]):
        fun['L'+str(i)]=lambda x,s=s:mul((0,s),x)
        fun['R'+str(i)]=lambda x,s=s:mul(x,(0,s))
        fun['C'+str(i)]=lambda x,s=s:(table[x[0]][s],x[1])
        fun['D'+str(i)]=lambda x,s=s:(table[table[s][x[0]]][inv[s]],table[table[s][x[1]]][inv[s]])
    fun['C2']=lambda x:(table[x[0]][130],x[1]) # scalar omega
    fun['F']=lambda x:(frob(x[0]),frob(x[1]))
    fun['lV']=lambda x:mul((I,I),x);fun['rV']=lambda x:mul(x,(I,I))
    fun['dV']=lambda x:mul(mul((I,I),x),(I,I))
    names=['L0','L1','R0','R1','C0','C1','C2','F','lV','rV']
    matrices={k:packed([c.p[c.ids[f(c.G[i])]] for i in c.rem]) for k,f in fun.items()}
    def action(x,k):
        coeff=(C.c_uint64*54).from_buffer_copy(x.to_bytes(432,'little'))
        out=(C.c_uint64*164)();c.lib.action82(matrices[k],coeff,out)
        t=0
        for j in range(81,-1,-1):t=(t<<(82-j))|((int(out[2*j])|(int(out[2*j+1])<<64))>>j)
        return t
    for x in rows:
        for k in names:
            w=reduced(action(x,k),sub)
            if w:sub[w.bit_length()]=w;rows.append(w)
    print('closure',orig,len(sub),'target survives',bool(reduced(target,sub)),flush=True)
    if not reduced(target,sub):return
    # Quotient basis uses nonpivot positions. Fully reduce each column to
    # those coordinates once, then all coinvariant calculations have dim<=168.
    normal=[];free=[]
    for k in range(3403):
        if k+1 not in sub:normal.append(1<<len(free));free.append(k)
        else:
            v=sub[k+1]^(1<<k);w=0
            while v:
                t=v&-v;w^=normal[t.bit_length()-1];v^=t
            normal.append(w)
    def rem(x):
        y=0
        while x:
            t=x&-x;y^=normal[t.bit_length()-1];x^=t
        return y
    goal=rem(target)
    gens={k:[rem(action(1<<j,k)^(1<<j)) for j in free] for k in fun}
    sets={'S_L':['L0','L1'],'S_R':['R0','R1'],'S_C':['C0','C1'],'scalar':['C2'],'Frob':['F'],
          'S_diag':['D0','D1'],'base_conj_seed':['dV']}
    def addset(seq):
        b={}
        for k in seq:
            for x in gens[k]:
                v=reduced(x,b)
                if v:b[v.bit_length()]=v
        return len(free)-len(b),bool(reduced(goal,b))
    groups={}
    for n in range(1,6):
        for t in combinations(list(sets)[:5],n):
            s='*'.join(t);groups[s]=addset(sum((sets[k] for k in t),[]))
    for name,seq in [('S_diag',['D0','D1']),('S_diag*F',['D0','D1','F']),('S_diag*dV',['D0','D1','dV']),
        ('S_diag*dV*F',['D0','D1','dV','F']),('Q_L',['L0','L1','lV']),('Q_R',['R0','R1','rV']),
        ('Q_L*Q_R',['L0','L1','lV','R0','R1','rV'])]:groups[name]=addset(seq)
    for s,val in groups.items():print(s,*val)
if __name__=='__main__':main()
