"""Independent last test for the trace colorings, by ternary interpolation."""
from itertools import product
from check_circle import N,R,INDEX,solve,lag
import linear_trace as lt


def assemble(columns,c):
    return [c[i%3] if i%37==0 else columns[INDEX[i%37]][i%3]for i in range(111)]


def test(a,y,n):
    m=[y[j]for j in R]
    assert y[0] in (1,7)
    # Take only (1,d) and (1,-d), d=2^k for k=0,...,5.
    ids=[next(i for i in range(111) if i%3==1 and i%37==j)for j in R]
    first=[lag(a,i)for i in ids]
    def residual(v,q):
        w=assemble([(h+j,j-i,j+i)for h,i,j in zip(m,v,q)],(1,0,0))
        f=[(u+lag(w,i))%3 for i,u in zip(ids,first)]
        return ([x-y for x,y in zip(f,f[6:])],
                [x+y for x,y in zip(f,f[6:])]+[sum(m)+sum(q)+2])
    x0,y0=residual(N,N)
    vc=[];qc=[]
    for j in range(12):
        t=[int(i==j) for i in range(12)]
        vc.append([u-v for u,v in zip(residual(t,N)[0],x0)])
        qc.append([u-v for u,v in zip(residual(N,t)[1],y0)])
    opts={}
    for row in product((-3,-1,1,3),repeat=3):
        i,j,k=row
        opts.setdefault((sum(row),(j-k)%3,(i-sum(row))%3),[]).append(row)
    c=[0]*6
    for v in solve(vc,[-x for x in x0]):
        c[0]+=1
        left,right=residual(v,N)
        assert all(x%3==0 for x in left)
        for q in solve(qc,[-x for x in right]):
            c[1]+=1
            lists=[opts.get(key,())for key in zip(m,v,q)]
            if not all(lists):continue
            c[2]+=1
            if sum(abs(i)==3 for l in lists for i in l[0])!=n:continue
            c[3]+=1
            for t in product(*lists):
                center=tuple(v-3*sum(u[i]for u in t) for i,v in enumerate((-5,3,3)))
                if center[0]!=1 or not all(abs(v)==3 for v in center[1:]):continue
                b=assemble(t,center)
                assert sum(b)==1 and all(sum(b[i::37])==y[i] for i in range(37))
                assert sum(i*i for i in a+b)==662
                c[4]+=1
                if all(lag(a,j)+lag(b,j)==-6 for j in range(1,56)):
                    c[5]+=1
    return c


def run():
    book=lt.read()
    for j in (4,5):
        a=lt.word(book['order'][j])
        rec=book['cases'][j]
        w=[sum(a[i::111])for i in range(111)]
        for k,y in enumerate(lt.margins(a,rec)):
            n=(662-127-sum(v*v for v in w))//24
            c=test(w,y,n)
            fields=rec['output'].splitlines()[k].split()
            print('check trace coloring',j,k,c,flush=True)
            assert c==list(map(int,fields[5:10]))+[0]


if __name__=='__main__':run()
