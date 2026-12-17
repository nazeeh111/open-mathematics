"""Ranks at 167 when the two signs have the common multiplier 10.

The certificate check reconstructs both lattices, all centers and short
totals, and checks the witnesses for each terminal rejection. Replay
also runs the two ball counts and the two independent completions.
"""
from collections import defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from traces import powers

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

E=Path(__file__).resolve().parents[1]/'evidence'
BOOK='67b9cc2af60459dd0ccc178ec2b361b63a3cd25ada123903c0f7ff8de50c4cbe'
G=powers()
S=65536
R=32768


def digest(data):
    return sha256(data).hexdigest()


def dot(a,b):return sum(2*(x*u+y*v)-x*v-y*u for x,y,u,v in zip(a,a[18:],b,b[18:]))


def parts(v):
    d=[1]
    sub=[]
    for i,x in enumerate(v):
        b=[]
        for j in range(i+1):
            s=dot(x,v[j])
            c=b if i==j else sub[j]
            for k in range(j):
                s,r=divmod(s*d[k+1]-b[k]*c[k],d[k])
                assert not r
            b.append(s)
        d.append(b[-1])
        sub.append(b[:-1])
    return d,sub
centers=((1,0,0,0,0,0),(1,0,1,1,1,0),(1,1,1,1,0,0))
units=[(0,0),(1,0),(0,1),(-1,-1),(-1,0),(0,-1),(1,1)]


def central(v):return tuple(q for t in range(3)for q in (v[t]%3-v[t+6]%3,v[t+3]%3-v[t+6]%3))


def noncentral(v,c):return tuple((q-c[2*t+k])//3 for t in range(3)for k,q in enumerate((v[t]-v[t+6],v[t+3]-v[t+6])))


@cache
def short():
    out=defaultdict(set)
    for f in ('normalized9','seven9','minus9'):
        for line in (E/(f+'.txt')).read_text().splitlines():
            a=list(map(int,line.split()))
            for i in (0,9):
                b=[(37-x)//2 for x in a[i:i+9]]
                # Only test transformations matching the normalized center.
                key=tuple(x%3 for x in b)
                assert set(key)<={0,1} and canonical(key)
                for k,d,c,j in canonical(key):
                    v=[b[(k*r+d)%9]for r in range(9)]
                    out[j].add(noncentral(v,c))
    assert [len(out[j])for j in range(3)]==[859,667,1181]
    return out


@cache
def canonical(key):
    ans=[]
    for k,d in product((1,2,4,5,7,8),range(9)):
        c=central([key[(k*r+d)%9]for r in range(9)])
        if c in centers:ans.append((k,d,c,centers.index(c)))
    return ans


@cache
def basis(e):
    info=json.loads((E/'rank-three-bases.json').read_bytes())[str(e)]
    B,A=info['B'],info['A']
    mat=[]
    for t,j in product(range(6),range(6)):
        q=[(37*t+9*(1<<j)*h)%333 for h in (1,10,26)]
        p=[(37*t-9*(1<<j)*h)%333 for h in (1,10,26)]
        mat.append([(sum(u[k]for u in (G[a]for a in q))+e*sum(G[a][k]for a in p))%167 for k in range(36)])
    mat=list(zip(*mat))
    assert all(list(v[:6])==[int(j==l)for l in range(6)]for j,v in enumerate(A))
    assert all(all((r[k]-sum(x*f[k]for x,f in zip(r[:6],A)))%167==0 for k in range(36))for r in mat)
    import four
    assert four.determinant([list(r[:6])for r in mat[:6]])%167
    assert len(A)==6 and all(len(u)==36 for u in A)
    assert len(B)==36 and all(len(r)==36 and all(sum(x*y for x,y in zip(r,f))%167==0 for f in A)for r in B)
    d,l=parts(B)
    assert all(x>0 for x in d) and d[-1]==3**18*167**12
    return B,A


def spec(cas):
    e=-1 if cas==0 else 1
    B,A=basis(e)
    z=cas>=4
    cap=26 if cas==0 else 13 if z else 27
    center=centers[(cas-1)%3]if cas else (0,)*6
    offset=[(1 if z else 2)*center[2*t+j]for j,t,i in product(range(2),range(3),range(6))]
    d,h=parts(B+[offset])
    assert d[-1]==0
    lines=[[cas,cap,*center]]
    for j,v in enumerate(B):
        lines.append([*v,S*d[j+1]//d[j],*(S*x//d[t+1]for t,x in enumerate(h[j]))])
    lines.append([*offset,*(S*x//d[t+1]for t,x in enumerate(h[-1]))])
    L=sorted(short()[(cas-1)%3])if cas else []
    return lines+[[len(L)]]+L


def source(cas):return ''.join(' '.join(map(str,k))+'\n'for k in spec(cas)).encode()


def array(c):
    shifts=set()
    for k,d in product((1,2,4,5,7,8),range(9)):
        h=[0]*9
        for t in range(3):
            for i in range(2):h[(k*(t+3*i)+d)%9]=c[2*t+i]
        shifts.add(central(h))
    return shifts


def initial(tag):
    B,A=basis(-1 if tag else 1)
    C=[centers[tag-1]]if tag else sorted(set.union(*(array(a)for a in centers)))
    assert len(C)==(1 if tag else 90)
    lines=[[tag,len(C)],*zip(*A),*C]
    return (E/'cosines.txt').read_bytes().strip()+b'\n'+''.join(' '.join(map(str,k))+'\n' for k in lines).encode()


def part(rows,lo,r):return b''.join(str(i).encode()+b' '+s+b'\n'for i,s in enumerate(rows[lo:r],lo))


def inverse(B):
    m=[(sum(((a&1)<<k)for k,a in enumerate(v)))|(1<<(36+j))for j,v in enumerate(B)]
    for k in range(36):
        j=next(i for i in range(k,36) if (m[i]>>k)&1)
        m[k],m[j]=m[j],m[k]
        for j in range(36):
            if j!=k and ((m[j]>>k)&1):m[j]^=m[k]
    for i,a in enumerate(m):
        assert a%(1<<36)==1<<i
        assert all((sum((a>>(36+j)&1)*B[j][k] for j in range(36))-int(i==k))%2==0 for k in range(36))
    return [a>>36 for a in m]


@cache
def parity(tag):
    B,A=basis(-1 if tag else 1)
    d,mu=parts(B)
    inv=inverse(B)
    C=[centers[tag-1]] if tag else sorted(set.union(*(array(c)for c in centers)))
    assert len(C)==(1 if tag else 90)
    out=[[tag,len(C)]]
    for j,b in enumerate(B):
        out.append([inv[j],R*d[j+1]//d[j],*b,*((2*R*u+d[i+1])//(2*d[i+1])for i,u in enumerate(mu[j]))])
    seq=[2*t+k for k,t,i in product(range(2),range(3),range(6))]
    if not tag:
        p=[parts(B+[[2*int(j==t)for j in seq]])[1][-1]for t in range(6)]
    for c in C:
        if tag:out.append([*c,*([0]*72)]);continue
        sh=[2*c[k]for k in seq]
        v=[sum(x*w for x,w in zip(c,z))for z in zip(*p)]
        a=[(2*R*t+d[k+1])//(2*d[k+1])for k,t in enumerate(v)]
        out.append([*c,*sh,*a])
    return ''.join(' '.join(map(str,x))+'\n'for x in out).encode()


def orbit_input(k,records):
    B,A=basis(1 if k else -1)
    a=spec(k)
    t=a[37][:36]
    d,L=parts(B+[t])
    R=32768
    data=[a[0]]
    for j in range(36):
        data.append([*B[j],R*d[j+1]//d[j],*((2*R*u+d[i+1])//(2*d[i+1])for i,u in enumerate(L[j]))])
    data.extend([[*t,*((2*R*u+d[i+1])//(2*d[i+1])for i,u in enumerate(L[-1]))],*A,*a[38:],[len(records)]])
    return ''.join(' '.join(map(str,line))+'\n'for line in data).encode()+b''.join(records)


def norm(p):
    a,b=p
    return a*a-a*b+b*b


@cache
def cosine():
    a=list(map(int,(E/'cosines.txt').read_text().split()))
    assert len(a)==334 and a[0]==25846028
    return a[1:]


def word_test(tag,line):
    label,i,m,q,bad,w=line.split()
    assert label=='v' and len(w)==39 and set(w)<=set('0123456')
    i,m,q,bad=map(int,(i,m,q,bad))
    assert 0<=m<=27 and -1<=bad<36
    # Expand in ordinary order for the exact vanishing and height tests.
    center=tuple(a for c in w[12::13]for a in units[int(c)])
    if tag:assert center==centers[tag-1]
    else:assert center in all_centers()
    slots=[12]*37
    for j in range(36):slots[pow(2,j,37)]=j%12
    terms=[]
    height=0
    qminus=0
    for t in range(3):
        v=[int(w[13*t+k])for k in slots]
        a,b=map(sum,zip(*(units[k]for k in v)))
        height+=norm((a,b))
        for j,k in enumerate(v):
            if k:
                sign=1 if k<=3 else -1
                terms.append((t+3*((k-1)%3),j,sign))
        for j in range(1,19):
            x,y=units[v[j]]
            u,z=units[v[-j]]
            qminus+=norm((x-u,y-z))
    assert len(terms)==3*m+sum(c!='0'for c in w[12::13])
    assert qminus==3*q and ((q>=27)if tag else 1<=q<=26)
    assert all(sum(s*G[(37*r+9*j)%333][t]for r,j,s in terms)%167==0 for t in range(36))
    # Direct cosine coordinates of the value, including the factor
    # omega for the second real coordinate.
    cc=cosine()
    for h in range(36):
        f=1+3*(h//12)
        g=pow(2,h%12,37)
        x,y=[sum(s*cc[(37*r*f+9*j*g+k)%333]for r,j,s in terms)for k in (0,111)]
        if 4*(x*x+x*y+y*y)>3*12924000**2:
            assert h==bad
            return i,w,False
    assert bad==-1 and height>166
    return i,w,True


@cache
def all_centers():
    f=set.union(*(array(c)for c in centers))
    assert len(f)==90
    return f


def walk_info(k,record):
    line=record['last'].split()
    assert line[0]=='done'
    tag,cap,order,nodes,leaves,inside,legal,shorter,selected,kept=map(int,line[1:])
    assert tag==k and cap==spec(k)[0][1] and order==[108,12,2,4,12,2,4][k]
    assert 0<=kept<=selected==shorter<=legal<=inside<=leaves and nodes>0
    assert len(bytes.fromhex(record['digest']))==32
    rows=record['counts']
    assert len(rows)==cap+2
    token,index,total,vis,ops=rows[0].split()
    assert token=='orbits' and int(index)==k and int(total)>0 and int(vis)>=inside and int(ops)==order
    a=[list(map(int,r.split()))for r in rows[1:]]
    assert [i for i,_,_ in a]==list(range(cap+1))
    assert all(x>=y>=0 for i,x,y in a)
    assert sum(x for i,x,y in a)==inside and sum(y for i,x,y in a)==shorter
    assert (kept==0)==(k>=4)
    assert len(record['blocks'])==(kept+255)//256
    return kept


def terminal(k,n,blocks):
    terms=[]
    for j,a in enumerate(blocks):
        word=a[-1].split()
        assert word[0]=='done'
        tag,m,s1,s2,pairs,both,legal,selected,small,z1,z2=map(int,word[1:])
        assert k==tag and m==min(256,n-256*j)
        assert 0<s1<=s2 and pairs>=both>=legal>=selected==len(a)-1
        assert small>=0 and z1==z2==0
        hits=[word_test(k,t) for t in a[:-1]]
        assert small==sum(x[-1]for x in hits)
        assert all(j*256<=i<j*256+m for i,w,y in hits)
        terms+=hits
    assert len(set(terms))==len(terms)
    return terms


def execute(cache,name,tag,data):
    path=cache.folder/'rank-three.in'
    path.write_bytes(data)
    f=cache.job(name,[cache.compile(tag)],stdin=path,err=None)
    return f.read_bytes()


def replay_case(cache,k,row):
    n=walk_info(k,row)
    data=execute(cache,'rank-walk-'+str(k),'rank_walk',source(k))
    assert digest(data)==row['digest']
    lines=data.splitlines(keepends=True)
    assert lines.pop().decode().strip()==row['last'] and len(lines)==n
    check=execute(cache,'rank-count-'+str(k),'rank_orbits',orbit_input(k,lines))
    assert check.decode().splitlines()==row['counts']
    if not n:return
    rows=data.splitlines()[:-1]
    raw=initial(k)
    for j,out in enumerate(row['blocks']):
        data=raw+part(rows,j*256,j*256+256)
        f=execute(cache,'rank-match-%d-%d'%(k,j),'rank_match',data)
        assert f.decode().splitlines()==out
    a=parity(k)
    batch=4096 if k else 256
    for lo in range(0,n,batch):
        f=execute(cache,'rank-parity-%d-%d'%(k,lo),'rank_parity',a+part(rows,lo,lo+batch))
        out=f.decode().splitlines()
        compare_parity(k,lo,min(n,lo+batch),row['blocks'],out)


def compare_parity(k,lo,hi,blocks,out):
    values=[]
    for lines in blocks[lo//256:(hi+255)//256]:
        for row in lines[:-1]:
            _,j,m,q,b,w=row.split()
            values.append('word '+j+' '+w)
    assert sorted(out[:-1])==sorted(values)
    head,tag,n,calls,leaves,eligible,admissible,valid=out[-1].split()
    assert head=='done' and int(tag)==k and int(n)==hi-lo and int(calls)>0
    assert int(leaves)>=int(eligible)>=int(admissible)>=int(valid)==len(values)


def verify(cache=None):
    raw=(E/'rank-three.json').read_bytes()
    assert digest(raw)==BOOK
    book=json.loads(raw)
    assert len(book)==7
    for k,row in enumerate(book):
        n=walk_info(k,row)
        words=terminal(k,n,row['blocks'])
        print('Rank over F167, case',k,n,'candidates',len(words),
              'excluded at nine',sum(t[-1]for t in words))
        if cache is not None:replay_case(cache,k,row)


if __name__=='__main__':
    verify()
