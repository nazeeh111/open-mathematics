"""Restore the two distance-82 trials and check all their lags directly."""
from pathlib import Path
import json
import reverse_check as rev
import lift

def unpack(pair,row):
    k,s,a,b,c,d=row.split()
    assert k=='trial'
    M=rev.Direct(pair)
    v=rev.trits(2*M.d,int(a),int(b))
    z=rev.trits(M.d+3,int(c),int(d))
    assert z[0] and z[1] and z[-1]==1
    g=z[0]
    def scale(q):return [j*g%3 for j in q]
    x=scale(v);y=scale(z[2:-1]);t=z[1]*g%3
    assert not any(M.differences(x,y,t))
    u,r=M.expand(x,y,t)
    A,B=map(lift.decode,(u,r))
    assert all(sum(w)==1 and set(w)=={-1,1}for w in (A,B))
    assert A[0]==1 and all(A[i]==-A[-i]for i in range(1,333))
    for w,P in zip((A,B),pair):
        assert [sum(w[j::111])for j in range(111)]==list(P)
    rho,beta=divmod(int(s),3)
    mult=(100-g*rho*111)%333
    shift=(-111*g*beta)%333
    changed=[sum(w[j]!=w[(mult*j+k)%333]for j in range(333))for w,k in ((A,0),(B,shift))]
    assert sum(changed)==82
    values=[sum(w[j]*w[j-h]for w in (A,B)for j in range(333))for h in range(333)]
    assert values[0]==666 and values[1]!=-2
    def signs(w):return ''.join('+'if t==1 else'-'for t in w)
    return dict(record=row,a=signs(A),b=signs(B),multiplier=mult,shift=shift,changed=changed,
                failed=sum(y!=-2 for y in values[1:]),correlations=values)
def check():
    data=json.loads(Path(__file__).with_name('boundary.json').read_text())
    assert len(data)==2
    assert sorted(r['correlations'][1]for r in data)==[-18,34]
    for r in data:
        y=unpack(lift.words()[1],r['record'])
        assert y==r
        print('Multiplier',r['multiplier'],'shift',r['shift'],'changes',r['changed'],
              'first six',r['correlations'][1:7],'failed lags',r['failed'])
if __name__=='__main__':check()
