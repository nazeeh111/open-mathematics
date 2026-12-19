"""Rank modulo 167 for a solution with common multiplier 73.

The default check authenticates the lattice data and the final counts.
replay.py --rank-even repeats both enumerations of the first components,
the two methods for the second component and both final tests.
"""
from functools import cache
from itertools import combinations, product
import json

from rank_three import E, G, R, S, central, digest, parts


if not __debug__:
    raise SystemExit("Run with assertions enabled.")

BOOK='afdb3cc1228abf3e9c72238bf23a9818790fcd33fb00fc1d9a6a0be5d0ba95df'


def text(rows):
    return ''.join(' '.join(map(str,v))+'\n' for v in rows).encode()


def conditions(e):
    mat=[]
    for c,t,j in product(range(2),range(3),range(6)):
        v=[0]*36
        for k,s in product(range(3),(1,-1)):
            h=(2**j*pow(10,k,37))%37
            a=(37*(t+3*(c-e*k))+9*s*h)%333
            v=[(x+y)%167 for x,y in zip(v,G[a])]
        mat.append(v)
    mat=list(map(list,zip(*mat)))
    # F vanishes in a field of degree 36. Each part covers an eigenspace.
    return mat


def null(e):
    a=conditions(e);I=list(range(36));p=167
    piv=[]
    for j in I:
       w=len(piv)
       t=next((i for i in range(w,len(a))if a[i][j]),None)
       if t is None:continue
       piv.append(j)
       a[t],a[w]=a[w],a[t]
       h=pow(a[w][j],-1,p)
       a[w]=[x*h%p for x in a[w]]
       for i in I:
          if i!=w and a[i][j]:
             a[i]=[(x-y*a[i][j])%p for x,y in zip(a[i],a[w])]
    assert len(piv)==6
    assert not any(any(v) for v in a[6:])
    return a[:6]


def valid(e,B):
    a=conditions(e)
    d,l=parts(B)
    assert len(B)==36 and all(len(v)==36 for v in B)
    assert all(sum(x*y for x,y in zip(v,m))%167==0 for v in B for m in a)
    assert all(sum(v[i::6])%3==0 for v in B for i in range(6))
    assert min(d)>0 and d[-1]==3**30*167**12
    assert all(4*x<=y<=64*x for x,y in zip(d,d[1:]))
    assert all(abs(x)<=20 for v in B for x in v)
    return d,l


def norm(v):return v[0]**2+v[1]**2-v[0]*v[1]


@cache
def centers():
    candidates=set()
    for s in combinations(range(9),4):
        labels=[]
        for k,l in product((1,2,4,5,7,8),range(9)):
            y=[int((k*i+l)%9 in s)for i in range(9)]
            labels.append(central(y))
        candidates.add(min(labels))
    assert len(candidates)==4
    return sorted(candidates)


def affine(c,step=3):return [step*c[2*t+k] for k,t,j in product(range(2),range(3),range(6))]


@cache
def basis(e):
    B=json.loads((E/'rank-even-bases.json').read_bytes())[str(e)]
    d,l=valid(e,B)
    return B,d,l


def result(c):
    if c:
        C=centers()[c-1]
        return C,41 if c==3 else 40
    return [0]*6,45


def load(c):
    C,q=result(c)
    B,d,l=basis(0 if c else 1)
    sh=affine(C)
    _,u=parts(B+[sh])
    data=[[c,q,*C]]
    for j,row in enumerate(B):
        data.append([*row,S*d[j+1]//d[j],*(S*x//d[t+1]for t,x in enumerate(l[j]))])
    data.append([*sh,*(S*x//d[t+1]for t,x in enumerate(u[-1]))])
    return text(data)


@cache
def forms(e):
    B,d,l=basis(e)
    p=1000003
    v=[q+[-501*int(i==j) for j in range(36)] for i,q in enumerate(B)]
    for k in range(36):
        i=next(i for i in range(k,36)if v[i][k]%p)
        v[k],v[i]=v[i],v[k]
        m=pow(v[k][k],-1,p)
        v[k]=[x*m%p for x in v[k]]
        for j,q in enumerate(v):
            if j!=k and q[k]%p:
                v[j]=[(x-q[k]*y)%p for x,y in zip(q,v[k])]
    D=[[((x+p//2)%p)-p//2 for x in q[36:]]for q in v]
    assert all(sum(x*y for x,y in zip(u,v))==-501*(i==j)
        for i,u in enumerate(D)for j,v in enumerate(zip(*B)))
    lines=[]
    for j,row in enumerate(B):
        lines.append([*row,S*d[j+1]//d[j],*(S*x//d[t+1]for t,x in enumerate(l[j]))])
    return lines+D


@cache
def centerall():
    cs=set()
    for c in combinations(range(9),4):
        cs.add(central([int(i in c) for i in range(9)]))
    assert len(cs)==117
    return sorted(cs)


@cache
def prefix(tag):
    C=([result(tag)[0]]if tag else centerall())
    rows=[[tag,len(C)]]
    for e in range(3):rows+=forms(e)
    B,d,l=basis(0)
    for c in C:
        sh=affine(c)
        z=[-sum(x*y for x,y in zip(sh,k)) for k in zip(*forms(0)[36:])]
        offset=[]
        for i in range(36):
            a=z[i]*d[i+1]+sum(z[j]*l[j][i]for j in range(i+1,36))
            offset.append(S*a//(501*d[i+1]))
        if c==C[0]:
            _,u=parts(B+[sh])
            assert offset==[S*x//d[t+1]for t,x in enumerate(u[-1])]
        rows.append([*c,*offset])
    return text(rows)


@cache
def space(e,twist=False):
    B=basis(e)[0]
    if twist:
        B=[[*(x+y for x,y in zip(t,t[18:])),*(2*y-x for x,y in zip(t,t[18:]))]for t in B]
    d,l=parts(B)
    assert d[-1]==167**12*3**(30+36*int(twist))
    # Compute scaled projections of standard unit vectors by taking
    # Gram-Schmidt residuals and dividing by their squared lengths.
    mat=conditions(e)
    a=null(e)
    assert all(sum(x*y for x,y in zip(v,row))%167==0 for v in B for row in mat)
    rr=[]
    for i in range(36):
        t=[]
        for j,row in enumerate(B):
            u=2*row[i]-row[(i+18)%36]
            for k in range(j):
                u,v=divmod(u*d[k+1]-l[j][k]*t[k],d[k])
                assert not v
            t.append(u)
        rr.append(t)
    def rounded(x,y):return (2*R*x+y)//(2*y)
    b=[[*r,R*d[j+1]//d[j],*(rounded(x,d[i+1])for i,x in enumerate(l[j])),
        *(rounded(t[j],d[j+1])for t in rr)] for j,r in enumerate(B)]
    return b,a


def altinput(k):
    b,a=space(int(k==0))
    return text([[k,*result(k)[0]],*b,*a])


def params(e,k):
    c=result(k)[0]
    cap=3*((83-sum(norm(c[i:i+2])for i in (0,2,4)))//2)
    rows=[[e,k,cap]]
    for j in range(3):rows.extend(space(j)[1])
    if e==2:
        for j in (1,2):rows.extend(space(j,True)[0])
    a=centerall()
    rows+=[[len(a)],*a]
    return text(rows)


def output_name(path,label,program,data,args=(),sources=(),err=b''):
    f=path.folder/(label+'.in')
    f.write_bytes(data)
    return path.job(label,[path.compile(program),*args],stdin=f,sources=sources,err=err)


def controls(state):
    # Insert first components by hand, skipping the first lattice test.
    # Both have the all-zero extension. Only the second extension passes
    # the order-nine test, with partner ((-8,-2),(-3,2),(5,-2)).
    empty=b'0 3 '+b'Y'*18+b'\ndone 1\n'
    table=state.folder/'rank-zero.txt'
    table.write_bytes(empty)
    for k,key,v in ((3,'zero',empty),(1,'nonzero',b'18 3 qYYYYYnYYYYYYYYYYY\ndone 1\n')):
        f=state.folder/('rank-'+key+'.txt')
        f.write_bytes(v)
        p=output_name(state,'even-'+key+'-primary','rank_even_join',
                      prefix(k)+v,[0,table],[table],None)
        q=output_name(state,'even-'+key+'-other','check_even_join',params(0,k),
                      [f,table,table,'zero-test'],[f,table,table])
        a=p.read_text().splitlines()
        b=q.read_text().splitlines()
        assert b[:-1]==[f'hit {k} 0 2 0']*2
        if k==3:
            assert len(a)==1 and a[-1].endswith(' 1 1 0')
        else:
            assert len(a)==2 and a[0].startswith('hit 1 0 3 ') and a[0].endswith(' 18 0 0')


def first_lists(state,data):
    # Keep the two disjoint ranges of the e=1 table in their traversal orders.
    parts=[]
    for k,record in enumerate(data['walks']):
        raw=output_name(state,'even-walk-'+str(k),'rank_even_walk',load(k)).read_bytes()
        j=raw.rfind(b'done ')
        assert j>=0 and raw[j:].decode().strip()==record['last']
        stream=raw[:j]
        if not k:
            split=[bytearray(),bytearray()]
            for line in stream.splitlines(keepends=True):
                split[int(line.split(None,1)[0])>40].extend(line)
        else:split=[stream]
        paths=[]
        assert len(split)==len(record['lists'])
        for i,(v,(size,sha))in enumerate(zip(split,record['lists'])):
            assert v.count(b'\n')==size and digest(v)==sha
            path=state.folder/f'even-part-{k}-{i}.txt'
            with path.open('wb')as f:
                f.write(v)
                f.write(f'done {size}\n'.encode())
            paths.append(path)
        part=output_name(state,'even-mass-'+str(k),'check_even_walk',altinput(k),
                         paths,paths)
        assert part.read_text().splitlines()==record['mass']
        parts.append(paths)
    return parts


def replay(state,data):
    controls(state)
    lists=first_lists(state,data)
    for k,paths in enumerate(lists):
        source=prefix(k)+paths[0].read_bytes()
        for mode in range(3):
            row=data['walks'][k]['joins'][mode]
            key=f'{mode}-{k}'
            f=lists[0][int(mode==1)]
            p=output_name(state,'even-join-'+key,'rank_even_join',source,[mode,f],[f],None)
            assert p.read_text().splitlines()==[row[0]]
            files=[paths[0],*lists[0]]
            p=output_name(state,'even-direct-'+key,'check_even_join',params(mode,k),files,files)
            assert p.read_text().splitlines()==[row[1]]


def extract(line,tag):
    label,*v=line.split()
    assert label==tag
    a=list(map(int,v))
    assert min(a)>=0
    return a


def walk_info(k,row):
    tag,q,g,nodes,leaves,inside,legal,possible,admit,kept=extract(row['last'],'done')
    assert (tag,q)==(k,result(k)[1])
    assert leaves>=inside>=legal>=possible>=admit>=kept>0
    assert sum(x for x,h in row['lists'])==kept and len(row['lists'])==1+(k==0)
    assert all(len(bytes.fromhex(h))==32 for x,h in row['lists'])
    a,ops,v,t=extract(row['mass'][0],'checked')
    assert a==k and 3*ops==g and v>0 and nodes>0 and t>=inside
    counts=[list(map(int,l.split()))for l in row['mass'][1:]]
    assert [i for i,w,x,y,z in counts]==list(range(q+1))
    assert all(w>=x==y>=z>=0 and ops*z>=x for i,w,x,y,z in counts)
    assert [sum(v[j] for v in counts) for j in (1,2,4)]==[inside,admit,kept]
    if not k:assert row['lists'][0][0]==sum(v[4]for v in counts[:41])
    return row['lists'][0][0]


def comparisons(mode,k,number,rows):
    a,b=rows
    u,z,vis,leaves,pairs,legal,third,nodes,final,bound,keys,got,valid,local,hits=extract(a,'done')
    assert u==k and z==number
    assert (vis>0)==(mode==2) and leaves>=pairs>=legal
    assert (keys==got==0 if mode==2 else got>=keys>0 and leaves==0)
    assert nodes>=third>0 and final>=bound==valid==local==hits==0
    v,m,y,total,t,tries,active,steps,big,wide=extract(b,'done')
    assert [v,m,y]==[k,mode,number] and total==(legal if mode==2 else got)
    assert (big>0)==(mode==2) and wide==pairs
    assert total>=t>0 and 2*t>=tries>=active>0 and steps>0
    return total,third


def verify(state=None):
    b=(E/'rank-even.json').read_bytes()
    assert digest(b)==BOOK
    data=json.loads(b)
    assert len(data['walks'])==5
    assert set(centers())<=set(centerall())
    for e in range(3):
        forms(e)
        space(e)
        if e:space(e,True)
    for k,row in enumerate(data['walks']):
        expected=[digest(v) for v in [load(k),prefix(k),altinput(k),*[params(j,k)for j in range(3)]]]
        assert row['parameters']==expected
        n=walk_info(k,row)
        assert len(row['joins'])==3
        counts=[comparisons(i,k,n,t) for i,t in enumerate(row['joins'])]
        print('Rank at 167 under 73, case',k,'first',n,'second',sum(x for x,y in counts),
              'third searches',sum(y for x,y in counts),'completions',0)
    if state is not None:
        replay(state,data)


if __name__=='__main__':
    verify()
