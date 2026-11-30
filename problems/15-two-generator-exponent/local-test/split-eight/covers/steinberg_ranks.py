"""Ordinary trace of four commuting odd-character/Steinberg projectors."""
from itertools import product
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from character_blocks import multiplicity
from sylow import I,table,MUL
def main():
    S=[s for s in range(256) if (MUL[s&3][s>>6]^MUL[s>>2&3][s>>4&3])==1]
    hp=[I]
    for _ in range(4):hp.append(table[hp[-1]][22])
    cset=[table[k][l] for k in hp for l in [I,130,195]]
    fA={(s,c):sum(table[table[s][A]][c]==A for A in range(256)) for s in S for c in cset}
    fH={(s,t):sum(table[table[s][h]][t]==h for h in S) for s in S for t in S}
    def f(s,t,c):return fA[s,c]*fH[s,t]
    tr={}
    for s,t,c in product(S,S,cset):
        n=f(s,t,c);n2=f(table[s][s],table[t][t],table[c][c])
        tr[s,t,c]=n+(n*n-n2)//2
    def st(s):
        if s==I:return 4
        if table[s][s]==I:return 0
        return 1 if table[table[s][s]][s]==I else -1
    weights=[(s,st(s)) for s in S if st(s)]
    # Verify the rational projector numerator squares to 15 times itself.
    for u in S:assert sum(a*b for s,a in weights for t,b in weights if table[s][t]==u)==15*st(u)
    traces={}
    for i,j,k,l in product(range(5),range(5),range(5),range(3)):
        s,t,c=hp[i],hp[j],cset[3*k+l]
        u=225*tr[s,t,c]
        L=15*sum(a*tr[table[x][s],t,c] for x,a in weights)
        R=15*sum(b*tr[s,table[t][y],c] for y,b in weights)
        LR=sum(a*b*tr[table[x][s],table[t][y],c] for x,a in weights for y,b in weights)
        traces[i,j,k,l]=u-L-R+LR,L-LR,R-LR,LR
    for key in [(0,0,1),(0,0,2),(1,0,1),(2,0,2),(3,0,2),(4,0,1)]:
        b,c,e=key;coeff=[[0]*15 for _ in range(4)]
        for (i,j,k,l),vs in traces.items():
            a=(-3*((b+c)*i+b*j+c*k)-5*e*l)%15
            for w in range(4):coeff[w][a]+=vs[w]
        ds=[multiplicity(v) for v in coeff];assert all(d%225==0 for d in ds)
        print(key,'ambient dimensions PP,SP,PS,SS:',*[d//225 for d in ds],'total',sum(ds)//225)
if __name__=='__main__':main()
