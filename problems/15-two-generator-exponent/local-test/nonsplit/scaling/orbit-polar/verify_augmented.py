"""Evaluate a combined raw-parity and plane-orbit certificate on the original graph."""
from collections import Counter
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
from verify_full import square_planes
from canonical import I,determinant,multiply


def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    mode='raw';data=json.loads((HERE/'augmented.json').read_text())
    assert len(data['seeds'])==len(set(data['seeds']))==272 and len(data['orbit_terms'])==4756 and len(data['single_terms'])==8
    sl=[h for h in range(256) if determinant(h)==1]
    m={h:[multiply(h,a) for a in range(256)] for h in sl}
    identity=(0,I)
    def mul(x,y):return x[0]^m[x[1]][y[0]],m[x[1]][y[1]]
    gen=[(I,I),(0,45),(0,47)]
    for a,h in gen[:]:
        inv=next(k for k in sl if m[h][k]==I)
        gen.append((m[inv][a],inv))
    order_count=Counter()
    def chain(word,target=False):
        v=identity
        for c in word:v=mul(v,gen['xadXAD'.index(c)])
        v2=mul(v,v)
        if target:assert v==(I,I)
        else:
            assert v!=identity and mul(v2,v2)==identity and (v[1]!=I or not determinant(v[0]))
            order_count[2 if v2==identity else 4]+=1
        g=identity;out=Counter()
        for c in 4*word:
            i='xadXAD'.index(c);next_g=mul(g,gen[i])
            if i%3:out[g,i%3]+=1;out[next_g,i%3]-=1
            else:out[g if not i else next_g,0]+=1 if not i else -1
            g=next_g
        assert g==identity
        return {e:n for e,n in out.items() if n}
    forms=[chain(w) for w in data['seeds']]
    assert order_count=={2:58,4:214}
    powers=[identity]
    for _ in range(4):powers.append(mul((0,22),powers[-1]))
    assert len(set(powers))==5 and mul((0,22),powers[-1])==identity
    terms=Counter()
    for k,j,a,h in data['orbit_terms']:
        assert 1<=k<=3 and 0<=j<len(forms) and h in m and 0<=a<256
        for s in powers:terms[j,mul(s,(a,h))]+=k
    for k,j,a,h in data['single_terms']:
        assert 1<=k<=3 and 0<=j<len(forms) and h in m and 0<=a<256
        terms[j,(a,h)]+=k
    records=[(k%4,g,forms[j]) for (j,g),k in terms.items() if k%4]
    assert len(records)==23788
    records.append((-1,identity,chain('x',True)))
    raw=Counter()
    planes=square_planes(sl,m);mins=[[min(a^v for v in p) for a in range(256)] for p in planes]
    totals=[Counter() for p in planes]
    probe=((0,I),0); paired=Counter()
    for n,g,form in records:
        shifted=[(mul(g,x),t,k) for (x,t),k in form.items()]
        for x,t,k in shifted:raw[x,t]+=n*k
        if n%2 and any((x,t)==probe and k%2 for x,t,k in shifted):
            for x,t,k in shifted:
                if k%2:paired[x,t]^=1
        for mp,acc in zip(mins,totals):
            vs=Counter();odd=Counter()
            for (a,h),t,k in shifted:
                e=mp[a],h,t
                vs[e]+=k
                if k%2:odd[e]+=1
            for e,k in vs.items():acc[e]+=n*(k-odd[e]*(odd[e]-1))
    assert all(not n%4 for ts in totals for n in ts.values())
    odd_edges=[e for e,n in raw.items() if n%2]
    moments=Counter()
    for (a,h),t in odd_edges:
        for i in range(8):
            if a>>i&1:
                for j in range(i+1):
                    if a>>j&1:moments[h,t,i,j]^=1
    assert not any(moments.values())
    if mode=='raw':assert not odd_edges
    nz=sorted((e,n%4) for e,n in raw.items() if n%4)
    print(len(records)-1,'terms from',len(forms),'bad words match all 14400 coordinates.')
    print('odd raw edges',len(odd_edges),'nonzero degree-one/two moments',sum(moments.values()))
    print('first remaining raw mod-four discrepancy',nz[:1])
    print('off-diagonal raw discrepancy at',probe,sorted(k for k,n in paired.items() if n and k!=probe)[:1])
if __name__=='__main__':main()
