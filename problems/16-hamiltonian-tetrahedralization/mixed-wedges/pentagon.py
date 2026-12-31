"""A true pentagonal facet with both aligned ends and two red branches."""
from fractions import Fraction as F
from pathlib import Path
import sys
assert __debug__ and len(sys.argv)<=2
folder=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'cactus-meshes'
sys.path.insert(0,str(folder))
from audit import Audit
from cactus import key


def verify():
    X={'x':(-1,1),'y':(1,1),'w':(2,0),'z':(-2,0),'v':(0,-1),
       'a':(0,2),'c':(-4,1),'d':(4,1),'e':(-2,-2),'f':(2,-2),
       'u':(-2,F(8,5)),'h':(2,F(8,5)),'r':(-F(5,3),F(4,3)),'s':(F(5,3),F(4,3))}
    T='xzy yzw zwv xya zxc xcr cru rua xar yds dsh hsa ysa ywd wdf wfv vfe vez zec'.split()
    P={i:tuple(int(15*v) for v in r)for i,r in X.items()}
    H={'a':7,'c':14,'d':12,'e':16,'f':16,'h':10,'r':5,'s':5,'u':9}
    V={i:P[i]+(15,20+H.get(i,0))for i in P}
    V['p']=(0,0,0,1)
    old=[key('p',*f)for f in T]
    path='pzca pcau rcau xrca xzca axzv pazv pavw axvw axwy ywda ysda shda phda pwda pwdf pwfv pvfe pvez pzec'.split()
    q=Audit(V)
    assert [set(f) for f in q.facets if len(f)>3]==[set('xyzwv')]
    for a,b,c in [('z','x','a'),('w','y','a')]:
        assert all(P[a][i]+P[c][i]==2*P[b][i] for i in range(2))
    assert set(V)-set.union(*(set(f)for f in q.facets if 'p' in f))==set('xyzvwrs')
    q.mesh(old)
    q.mesh([key(*c)for c in path],cycle=True)
    print("Pentagon",len(V),"vertices",len(T),"old",len(path),"new",q.pairs,"pairs")


if __name__=="__main__":
    verify()
