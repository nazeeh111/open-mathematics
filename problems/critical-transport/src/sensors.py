from fractions import Fraction as F
from itertools import product
from math import prod
import json
def measure():
    es={(0,1):F(55,100),(0,2):F(70,100),(1,2):F(83,100)}
    weights={s:prod(1+t*s[i]*s[j] for (i,j),t in es.items()) for s in product((-1,1),repeat=3)}
    z=sum(weights.values())
    out={str(i)+str(j):str(sum(p*s[i]*s[j] for s,p in weights.items())/z) for i,j in es}
    Q=[[es.get(tuple(sorted((i,j))),F(0))/3 for j in range(3)] for i in range(3)]
    f=[F(1),0,0]
    for _ in range(3):f=[sum(f[i]*Q[i][j] for i in range(3)) for j in range(3)]
    out['return3']=str(f[0])
    return out
if __name__=='__main__':print(json.dumps(measure(),indent=2))
