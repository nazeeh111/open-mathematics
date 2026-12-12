"""Split length-111 fibers over three signs with fixed length-nine sums."""
import json
from pathlib import Path
from check_pair import all_lags


def demand(ok, reason="check failed"):
    if not ok:
        raise ValueError(reason)


def check(x, y):
    d = len(x)
    m = 333//d
    demand(d in (3, 9, 37, 111, 333) and len(y) == d)
    for word in x, y:
        demand(sum(word)==1 and all(type(k) is int and k%2 and abs(k)<=m for k in word))
    demand(all_lags(x,y)==[668-2*m]+[-2*m]*(d-1), f"correlation at length {d}")


def project(word,d):
    return [sum(word[i::d]) for i in range(d)]


def orient(word, triple):
    for s in (1,-1):
        for h in (0,37,74):
            w = [word[(s*i+h)%111] for i in range(111)]
            if project(w,3)==triple:
                return w
    raise ValueError("different three-class sums")


def split(totals, cols):
    """Greedy binary matrix realization. Input and output use signs."""
    d = [(3+s)//2 for s in cols]
    x = [(len(d)+r)//2 for r in totals]
    demand(all(0<=t<=len(d) for t in x))
    mat = [[-1]*len(d) for _ in x]
    for j in sorted(range(len(d)), key=d.__getitem__, reverse=True):
        for i in sorted(range(3), key=x.__getitem__, reverse=True)[:d[j]]:
            x[i]-=1
            mat[i][j]=1
    demand(x==[0,0,0], "impossible prescribed margins")
    return mat


def crt(r,j):
    return (37*r+297*j)%333


def lift(x, r, unit=1):
    """x is a nine-compression, r an already oriented 111-compression.
    unit=1 is unrestricted. Optional invariance under 10, 73, 121 or 211.
    """
    demand(unit in (1,10,73,121,211))
    out=[0]*333
    for t in range(3):
        rows=[t,t+3,t+6]
        totals=[x[i] for i in rows]
        cols=[r[(37*t+75*j)%111] for j in range(37)]
        demand(sum(totals)==sum(cols))
        if unit==1:
            mat=split(totals,cols)
            for i,k in enumerate(rows):
                for j in range(37):
                    out[crt(k,j)]=mat[i][j]
            continue
        m=2 if unit==73 else 3
        orbits=sorted({tuple(sorted({(j*pow(unit,k,37))%37 for k in range(m)}))
                       for j in range(1,37)})
        demand(all(len(o)==m and len({cols[j] for j in o})==1 for o in orbits))
        twisted=unit%9!=1 and t!=0
        if twisted:
            demand(len(set(totals))==1 and abs(cols[0])==3)
            c=[cols[0]//3]*3
            mat=[[1 if i<(3+cols[o[0]])//2 else -1 for o in orbits] for i in range(3)]
        else:
            c=[1 if (v-1)%(2*m)==0 else -1 for v in totals]
            demand(all((v-e)%(2*m)==0 for v,e in zip(totals,c)) and sum(c)==cols[0])
            mat=split([(v-e)//m for v,e in zip(totals,c)], [cols[o[0]] for o in orbits])
        for i,k in enumerate(rows):
            out[crt(k,0)]=c[i]
            for q,o in enumerate(orbits):
                idx=crt(k,o[0])
                for _ in o:
                    out[idx]=mat[i][q]
                    idx=unit*idx%333
    demand(set(out)=={-1,1} and project(out,9)==list(x) and project(out,111)==list(r))
    demand(all(out[i]==out[i*unit%333] for i in range(333)))
    return out


def wide(x):
    """A lower bound for the radius of allowed individual length-nine sums."""
    return min(sum(abs(z)==1 for z in x[t::3]) -
               abs(sum(z//3 for z in x[t::3] if abs(z)==3)) for t in range(3))


def test_pair(pair, unit):
    for d in (3,9,37,111):
        check(*(project(x,d) for x in pair))
    demand(all(x[i]==x[i*unit%333] for x in pair for i in range(333)))


def diagonal(s):
    u,v,w,d,e=s
    return [u,d,e,v,d,e,w,d,e]


def graph_example(pair,unit,kind):
    profiles = {
        172: ((-17,1,11,-1,3),(-7,1,1,-3,5)),
        64: ((-17,1,11,1,1),(-1,7,7,-5,1)),
    }
    x,y=map(diagonal,profiles[kind])
    check(x,y)
    ans=[lift(z,orient(r,project(z,3)),unit) for z,r in zip((x,y),pair)]
    test_pair(ans,unit)
    return ans


if __name__=="__main__":
    import sys
    source=Path(sys.argv[1])
    pair=json.loads(source.read_text())
    check(*pair)
    result=graph_example(pair,int(sys.argv[2]),int(sys.argv[3]))
    print(json.dumps(result))
