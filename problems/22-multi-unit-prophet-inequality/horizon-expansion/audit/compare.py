from pathlib import Path
from fractions import Fraction as F
from math import isqrt
G,U,E,K=64,2**42,10**9,575
def read(name):
    return [tuple(map(int,line.split())) for line in Path(name+".txt").read_text().splitlines()]
def comparison(k,p,v,A,aunit):
    assert 0<=v<p<=U and A>0
    c=(k*(p-v)*E)//p
    b=min(c,E//2)
    z=c-k*(E//10000)
    left=12*G*aunit*z*z
    right=A*b*(E-b)
    assert z>0 and left>right, (k,left,right)
    # Strict rational lower bound in 10^-9 units on C_k - sqrt(v(C_k) A_k) - k/10^4.
    # Monotonicity of (C-delta)/sqrt(v(C)) transfers any larger tested delta.
    extra=z-1-isqrt(right//(12*G*aunit))
    assert extra>=0 and 12*G*aunit*(z-extra)**2>right
    return c,extra,left-right,F(left,right)
def main():
    original=read("recheck")
    online=read("independent")
    new=read("alternative") if Path("alternative.txt").exists() else []
    print("progress",len(original),len(online),len(new))
    old,alt=[],[]
    lower_delta,area_delta=[],[]
    for expected,(k,T,p,v,A,c) in enumerate(original,1):
        assert k==expected
        z=comp=comparison(k,p,v,A,E)
        assert comp[0]==c
        old.append((*comp,k))
        if len(online)>=k: assert online[k-1]==(k,T,v),(k,T,v,online[k-1])
        if len(new)>=k:
            K2,T2,P2,A2=new[k-1]
            assert (K2,T2)==(k,T)
            lower_delta.append(P2-p)
            area_delta.append(A*10**6-A2)
            assert P2>=p and A*10**6>=A2,(k,p,P2,A,A2)
            alt.append((*comparison(k,P2,v,A2,E*10**6),k))
    for label,allrows in [('original',old),('independent',alt)]:
        if allrows:
            print(label,"least extra, smallest determinant, smallest ratio")
            for index in (1,2,3):
                print(min(allrows,key=lambda row:row[index]))
    if alt:
        print("prophet differences",min(lower_delta),max(lower_delta))
        print("area differences",min(area_delta),max(area_delta))
    assert len(original)==len(online)==len(new)==K
    for k in [1,2,3,4,5,6,7,8,9,10,287,575]:
        print(original[k-1],new[k-1])
if __name__=="__main__": main()
