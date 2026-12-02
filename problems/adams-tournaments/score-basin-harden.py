"""Check two rotational boundary layers joined by a linearly ordered string of triples."""
from functools import lru_cache
from itertools import product
import importlib.util
import sys
from pathlib import Path

spec=importlib.util.spec_from_file_location('triangle_transfer',Path(__file__).with_name('score-basin-transfer.py'))
core=importlib.util.module_from_spec(spec)
spec.loader.exec_module(core)
lanes=core.lanes

def layer(codes,turns,cross):
    """Returns internal outgoing masks and the vertices each root residue beats."""
    n=len(codes)*3
    rows=[0]*n;out=[0]*3
    for q,(c,t) in enumerate(zip(codes,turns)):
        for i in range(3):
            rows[3*q+i]|=1<<(3*q+(i+t)%3)
            for j in range(3):
                if c>>((i-j)%3)&1:out[j]|=1<<(3*q+i)
    for i in range(3):
        for j in range(3,n):
            if cross>>((j%3-i)%3)&1:rows[i]|=1<<j
            else:rows[j]|=1<<i
    return tuple(rows),tuple(out)

@lru_cache(None)
def words(rows):
    result=[]
    def visit(s,last,used):
        result.append((s,last,used))
        opts=rows[last]&~used
        while opts:
            b=opts&-opts;opts^=b
            visit(s,b.bit_length()-1,used|b)
    for s in range(len(rows)):visit(s,s,1<<s)
    return result

def boundary_vector(block,top):
    rows,out=block;bound=1<<len(rows)
    result=[]
    for l,ls in enumerate(lanes):
        factors=[]
        for s,t in ls:
            f=[[0]*bound for _ in range(3)]
            if top:f[0][0]=1
            else:
                f[0][0]=int((t-s)%3==1)
                f[2][0]=1
            for first,last,used in words(rows):
                start=out[s]>>first&1
                finish=1-(out[t]>>last&1)
                if top:
                    f[1][used]+=start;f[2][used]+=start*finish
                else:
                    f[1][used]+=finish;f[0][used]+=start*finish
            factors.append(f)
        if len(ls)==2:
            for b in range(len(rows)):
                for mask in range(bound):
                    if mask>>b&1:
                        for v in factors[1]:v[mask]+=v[mask^(1<<b)]
        for st in product(range(3),repeat=len(ls)):
            t=factors[0][st[0]]
            v=sum(t) if len(ls)==1 else sum(x*factors[1][st[1]][bound-1-i] for i,x in enumerate(t))
            result.append(v if top or l%2==0 else -v)
    return tuple(result)

middle=layer([1],[1],0)
def full(top,bottom,k):
    blocks=[top]+[middle]*k+[bottom];n=3+sum(len(b[0]) for b in blocks)
    g=[2,4,1]+[0]*(n-3);offset=3
    for rows,outs in blocks:
        end=offset+len(rows);later=((1<<n)-1)^((1<<end)-1)
        for i,row in enumerate(rows):
            v=i+offset;g[v]|=row<<offset|later
            for s,out in enumerate(outs):
                if out>>i&1:g[s]|=1<<v
                else:g[v]|=1<<s
        offset=end
    return g

def hard(g):
    for i,r in enumerate(g):
        opts=r
        while opts:
            b=opts&-opts;opts^=b
            if not r&~g[b.bit_length()-1]&~b:return False
    return True

def prime(g):
    n=len(g);allmask=(1<<n)-1
    for i in range(n):
        for j in range(i):
            s=(1<<i)|(1<<j);pending=1<<j
            while pending:
                b=pending&-pending;pending^=b
                new=(g[i]^g[b.bit_length()-1])&~s
                s|=new;pending|=new
            if s!=allmask:return False
    return True

def options(top):
    # Boundary-local filters. A middle triple gives all possible shortcuts through
    # the other layers for arcs having both endpoints in root and this boundary.
    out=[]
    for turns in product((1,-1),repeat=2):
        for codes in product((0,1,3,7),repeat=2):
            for cross in range(8):
                desc=codes,turns,cross
                block=layer(*desc)
                g=full(block,middle,1) if top else full(middle,block,1)
                n=len(g)
                interior=set(range(3,9) if top else range(n-6,n))
                boundary=interior|{0,1,2}
                if any(not g[i]&~g[j]&~(1<<j)
                       for i in boundary for j in boundary if g[i]>>j&1 and (i in interior or j in interior)):
                    continue
                # Each proper module lying inside the boundary block remains a
                # module after the opposite boundary or middle changes.
                rows,root_out=block
                persistent=False
                for m in range(1,64):
                    if m.bit_count()<2:continue
                    outside=[row for i,row in enumerate(rows) if not(m>>i&1)]
                    if all((row&m) in (0,m) for row in [*outside,*root_out]):
                        persistent=True
                        break
                if persistent:continue
                out.append((desc,block,boundary_vector(block,top)))
    return out

def main():
    top=options(True);bottom=options(False)
    print('boundary choices',len(top),len(bottom),flush=True)
    values=[row[2] for row in top]
    for k in range(1,9):
        values=[core.advance(u,2) for u in values]
        found=[]
        for idx,(desc,a,_) in enumerate(top):
            for desc2,b,v in bottom:
                d=sum(x*y for x,y in zip(values[idx],v))-1
                if d>=0:
                    g=full(a,b,k)
                    if hard(g) and prime(g):found.append((d,desc,desc2,g))
        print('middle',k,'prime shortcut-complete nonnegative cases',len(found),flush=True)
        if found:
            best=max(found)
            print('maximum common change',best[0],'first',best[1],'last',best[2])
            print('rows',*best[3])
            _,first,last,_=best
            a,b=layer(*first),layer(*last)
            v=boundary_vector(a,True);end=boundary_vector(b,False)
            for j in range(25):
                delta=sum(x*y for x,y in zip(v,end))-1
                assert 405*delta==645215+90*j+(4277808*j-14675630)*10**j
                v=core.advance(v,2)
            g1=full(a,b,1)
            assert hard(g1) and prime(g1)
            print('formula checks',25,'one-middle base shortcut-complete and prime')
            if len(sys.argv)==2:
                with open(sys.argv[1],'w') as stream:
                    for _,_,_,g in found:print('rows',*g,file=stream)
            break
if __name__=='__main__':main()
