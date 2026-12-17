"""Reduction of the remaining quadratic primitive powers to single-word tests."""
from hashlib import sha256
import json

from quad_field import E, short_jobs, triples, N, cross

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

BOOK = 'c93e0a3486e9cd185f00055b5bf44751ecb2bd95698cc2c4a28607462930899c'

# Simple positive controls on the noncentral sites. Use v[0,0]=1,
# v[0,j] equal to omega*chi(j), chi(j) or -omega, respectively,
# after a possible nonsquare decimation. Other rows are zero.
# For h=1 take row 0 zero, row 1 all -1 and row 2 with center -1
# and the indicated signed character on all noncentral sites.
CONTROLS=[
    [501,37,1,76,2,0,1,0,0,0,0,0],
    [502,37,1,76,4,0,1,0,0,0,0,0],
    [503,37,1333,2,0,0,1,-36,0,0,0,0],
    [601,74,1370,76,2,1,0,0,-37,0,-1,0],
    [602,74,1370,76,4,1,0,0,-37,0,-1,0],
]


def jobs():
    out=[]
    for M,L,h,R,b,q,g in short_jobs():
        # Take a side forced to have 10. Prefer the test with one vanishing factor.
        choices=[i for i in range(2) if 10 in g[i]]
        assert choices
        i=min(choices,key=lambda x:(bool(q[x]%3),x))
        m,l,r,u=(M,L,R,h) if not i else (167-M,167-L,334-R,-h)
        assert m%3==1+u and u in (0,1)
        center=[(1,0),(0,0),(0,0)] if not u else [(0,0),(-1,0),(-1,0)]
        options=[]
        for w in triples(l,u):
            if any((x-a)%3 or (y-c)%3 for (x,y),(a,c) in zip(w,center)):continue
            if not u:
                assert w[1]==w[2]==(0,0)
                if w[0][1]<0:continue  # reversal of r
            assert sum(map(N,w))==l and cross(w)==(37*u,0)
            options.append([m,l,r,b,u,*[z for a in w for z in a]])
        assert len(options)==(2 if u or (r,b)==(145,11) else 1)
        out.extend(options)
    assert len(out)==28 and len({tuple(k) for k in out})==28
    return [[j,*a] for j,a in enumerate(sorted(out))]


def line(v):
    return ' '.join(map(str,v))+'\n'


def verify_control(job,primary,stream):
    # Check the form of every printed candidate by integer cyclic arithmetic.
    id,M,L,r,b,h,*totals=job
    if (r+b)%3 and not (r-b)%3:b=-b
    centers=(0,-1,-1) if h else (1,0,0)
    m=0
    for row in stream[:-1]:
        label,num,*data=row.split()
        assert label=='hit' and int(num)==id
        if primary:
            a,=data
            assert len(a)==39 and set(a)<=set('0123456')
            v=[[0]*37 for k in range(3)]
            for t in range(3):
                v[t][0]=int(a[t*13+12])-3
                for k in range(36):v[t][pow(2,k,37)]=int(a[t*13+k%12])-3
        else:
            p,n,u,w=map(int,data)
            assert not p&n and not u&w and max(p,n,u,w)<2**36
            assert (u|w)&~(p|n)==0
            parts=sorted({tuple(sorted((j,j*10%37,j*26%37))) for j in range(1,37)})
            v=[[0]*37 for _ in range(3)]
            for t in range(3):v[t][0]=centers[t]
            for k in range(36):
                sign=((p>>k)&1)-((n>>k)&1)
                loc=1+((u>>k)&1)+2*((w>>k)&1)
                for j in parts[k%12]:v[k//12][j]=sign*loc
        assert sum(bool(x) for z in v for x in z)==M
        word=[0]*333
        for t,z in enumerate(v):
            assert z[0]==centers[t]
            rates=[z.count(k)-z.count(-k) for k in (1,2,3)]
            assert [x-rates[2] for x in rates[:2]]==totals[2*t:2*t+2]
            for j,k in enumerate(z):
                if not k:continue
                a=next(l for l in range(j,333,37) if l%9==t+3*(abs(k)-1))
                word[a]=1 if k>0 else -1
        lag=[sum(word[j]*word[(j+s)%333] for j in range(333)) for s in range(333)]
        for s in range(111):
            a=[
                lag[next(i for i in range(s%37,333,37) if i%9==s%3+3*k)] for k in range(3)]
            if s%3:
                target=(0 if s%3==1 else 2)
                assert a[(target+1)%3]==a[(target+2)%3]
                assert a[target]-a[(target+1)%3]==h
            else:
                chi=1 if pow(s,18,37)==1 else -1
                assert a[1]==a[2] and 2*(a[0]-a[1])==2*M+(chi*b-r if s else 0)
        m+=1
    ans=list(map(int,stream[-1].split()[1:]))
    assert stream[-1].startswith('done ') and ans[0]==id and ans[-1]==m>0


def validate(book,cache=None):
    inputs=jobs()+CONTROLS
    assert len(inputs)==len(book)
    total=[0,0]
    restored=[0]*4
    table={True:[0]*5,False:[0]*5}
    for job,(item,first,second,weighted) in zip(inputs,book,strict=True):
        assert item==job
        for tag,lines in [('quad_sign',first),('check_quad_sign',second)]:
            if cache is not None:
                path=cache.folder/(tag+'-inputs.txt')
                path.write_text(line(job))
                cache.job(tag+'-'+str(item[0]),[cache.compile(tag)],stdin=path,
                          out=('\n'.join(lines)+'\n').encode())
            primary=tag=='quad_sign'
            if item in CONTROLS:
                verify_control(item,primary,lines)
                continue
            result,=lines
            key,idx,*counts=result.split()
            assert key=='done' and int(idx)==item[0]
            a=list(map(int,counts))
            assert len(a)==(10 if primary else 7)
            assert min(a)>=0 and a[-1]==0
            assert a[0]>=a[1]>=a[2] and a[-3]>=a[-2]
            if primary:
                assert a[3]<=36 and a[4]<=36*a[2]
                total[0]+=a[-3]
            else:total[1]+=a[-3]
        if job in CONTROLS:
            assert not weighted
            continue
        p=list(map(int,first[0].split()[2:]))
        a=list(map(int,second[0].split()[2:]))
        split=(job[3]*job[3]-37*job[4]*job[4])%3==0
        assert len(weighted)==(1 if split else 2)
        adj=[]
        for i,t in enumerate(weighted,1):
            marker,j,*values=t.split()
            w=list(map(int,values))
            assert marker=='done' and int(j)==item[0] and len(w)==7 and min(w)>=0 and w[-1]==0
            adj.append([w[k] for k in (0,1,4,5)])
            if cache is not None:
                expected='weight %d %d %d %d %d 0\n'%(item[0],*adj[-1])
                cache.job('quad-weights-%d-%d'%(i,job[0]),
                          [cache.compile('quad_sign'),i],stdin=path,out=expected.encode())
                cache.job('quad-orbit-%d-%d'%(i,job[0]),
                          [cache.compile('check_quad_sign'),i],stdin=path,out=(t+'\n').encode())
        u=[p[1] if split else p[0],p[2],p[7],p[8]]
        v=[a[k] for k in (0,1,4,5)]
        x=[6*n-d for n,d in zip(u,adj[0])]
        y=v if split else [6*n-d for n,d in zip(v,adj[1])]
        assert x==y and min(x)>=0 and (not split or x[0]==p[0])
        restored=[c+d for c,d in zip(restored,x)]
        table[split]=[c+d for c,d in zip(table[split],[1,*x])]
    assert table=={True:[22,32894,3830,7897524,38634],
                   False:[6,158816228,17847134,32483953440,179460306]}
    print('Quadratic primitive jobs',len(inputs)-len(CONTROLS),'phase assignments',total)
    print('After restoring the six rotations',restored)


def verify(cache=None):
    raw=(E/'quad333.json').read_bytes()
    assert sha256(raw).hexdigest()==BOOK
    validate(json.loads(raw),cache)


if __name__=='__main__':
    verify()
