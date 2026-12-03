"""First size at which a forward chain has increasing path-tuple counts to t."""
from math import comb


def threshold_table(limit):
    row=[1]+[0]*limit
    result=[]
    m=0
    while len(result)<limit:
        m+=1
        row=[1]+[(j+1)*row[j]+j*row[j-1] for j in range(1,limit+1)]
        while len(result)<min(limit,m):
            t=len(result)+1
            if row[t]<row[t-1]:
                break
            assert row[t]==sum((-1)**s*comb(t,s)*(t+1-s)**m for s in range(t+1))
            result.append(m)
    return result


if __name__=="__main__":
    out=threshold_table(100)
    print("t=1..20:",*out[:20])
    for t in (25,50,75,100):
        print(t,out[t-1])
