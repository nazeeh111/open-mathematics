"""Excluding 260 on one sign row and order three on the other.

The short check validates the records and survivor rows. The full replay
regenerates the lists, valuations, both residue characters and both sign
calculations. Run replay.py --extra to request it.
"""
from collections import Counter,defaultdict
from functools import cache
from itertools import product
from pathlib import Path
import json
import orthogonal as o
import ortho_symbols as ray
from orthogonal import E, sha, widths, corr, energy

if not __debug__:
    raise SystemExit('Run without Python optimization.')

DIGEST='ea1dee6409d6c2a7da463587f1349bf4b6d00b83475d30857379337eb7d18033'
VDIGEST='104596747f369d3944b3d58c5c897a6e20f402be538ef9a6f623bdb55b961cd4'
TAGS=('first','plus','minus','0','1','2')
COS=(E/'cosines.txt').read_bytes().rstrip()+b'\n'


def read():
    raw=(E/'orthogonal-extra.json').read_bytes()
    assert sha(raw)==DIGEST
    return json.loads(raw)


@cache
def vectors():
    raw=(E/'ray-vectors.json').read_bytes()
    assert sha(raw)==VDIGEST
    t=json.loads(raw)
    assert len(t)==8652 and all(t[i][0]<t[i+1][0] for i in range(len(t)-1))
    return t


@cache
def awidths(t):
    return [p for p in product(range(-21,22,2),repeat=3)if sum(p)==t]


def short_words(g):
    t=(((3,-1,-1),(-11,-5,17)),((-5,3,3),(13,-15,3)),
       ((11,-5,-5),(-13,5,9)),((-13,7,7),(-7,-3,11)))
    for q,(s,b) in enumerate(t):
        if g and q not in (1,):continue
        targets=defaultdict(list)
        for a,k,l in awidths(s[0]):
           if k!=l:continue
           for u,v,w in awidths(s[1]):
              X=(a,u,w,k,v,v,k,w,u)
              if min((u,v,w),(v,w,u),(w,u,v))!=(u,v,w)or energy(X)>585:continue
              targets[tuple(668*(i==0)-74-c for i,c in enumerate(corr(X)))].append(X)
        allowed={k[0]for k in targets}
        # Bucket the last ordered triple by energy.
        last=defaultdict(list)
        for y2 in ([3*(b[2]//3,)]if g else widths(b[2])):
            last[energy(y2)].append(y2)
        for y0 in widths(b[0]):
           if y0[0]!=min(y0):continue
           for y1 in ([3*(b[1]//3,)]if g else widths(b[1])):
              rem=energy(y0)+energy(y1)
              for e in allowed:
                for y2 in last.get(e-rem,()):
                   Y=tuple(j for z in zip(y0,y1,y2)for j in z)
                   if min(Y,Y[3:]+Y[:3],Y[6:]+Y[:6])!=Y:continue
                   for X in targets.get(corr(Y),()):
                       yield q,X,Y


@cache
def profiles():
    return [(g,q,X,Y) for g in (0,1) for q,X,Y in short_words(g)]


def decode(q,rr,pp,y):
    p=o.tr(pp);r=o.tr(rr)
    H=tuple((a-2*b-2*c)//3 for a,b,c in zip(y,p,r))
    M=tuple(a+2*b for a,b in zip(H,p))
    L=tuple(a+2*b for a,b in zip(H,r))
    B=(H,L,M)if q==1 else(L,M,H)
    assert all(k in (-3,-1,1,3)for a in B for k in a) and tuple(map(sum,zip(*B)))==y
    assert tuple(v[12]+3*sum(v[:12])for v in B)==((-11,-5,17),(13,-15,3),(-13,5,9),(-7,-3,11))[q]
    return B


def configurations(q,b,x0=None):
    for g,w,X,Y in profiles():
        if w!=q or (x0 is not None and X[0]!=x0):continue
        center=tuple(b[t][12] for t in range(3))
        c=o.sum3(tuple(o.sign(y)for y in Y))
        if c[0]!=center[0]:continue
        if g:
            if any(abs(y)!=3 for y in center[1:]):continue
            yield b,1,tuple(Y)
            yield b,2,tuple(Y)
        elif c==center:yield b,0,tuple(Y)

def sign_inputs(book):
    # For the fixed projections allow X even when its other entries
    # do not determine any central signs. Keep only X[0] as the tie.
    seen=set()
    h3=set()
    rare=set()
    first=o.record()
    for q in (0,1):
        n,rows=o.margins(q,first['jobs'][q]['join'],False)
        seen.update((b,g,y) for a,b,g,x,y in rows)
        for line in (E/o.JOIN[q]).read_text().splitlines()[:-1]:
            _,_,_,_,_,_,x0,dd,pp,rr,*data=line.split()
            b=decode(q,rr,pp,tuple(map(int,data[13:])))
            h3.update(configurations(q,b,int(x0)))
    for line in book['keep']:
        _,q,rr,pp,_,_,y,*rest=line.split()
        b=decode(int(q),rr,pp,tuple(2*int(i)-9 for i in y))
        rare.update(configurations(int(q),b))
    assert seen<=h3 and not h3&rare and (len(seen),len(h3),len(rare))==(6034,6544,761)
    # The sign test takes its conditions from B, g, Y only.
    # Fill the unused A,X fields to use the identical input format.
    blank=((1,)*13,)*3
    return [[(blank,b,g,Y,Y)for b,g,Y in sorted(rows)]for rows in (h3-seen,rare)]


def validate_survivor(line):
    # Reconstruct both mixed norms in natural cyclic order.
    (q,rr,pp,digits),d,x,d0,x0,left,right=ray.item(line)
    y=tuple(2*int(i)-9 for i in digits)
    b=decode(q,rr,pp,y)
    assert list(configurations(q,b))
    orbit=[12]*37
    for j in range(36):
        orbit[pow(2,j,37)]=j%12
    R,P,Y=[tuple(u[k]for k in orbit)for u in (o.tr(rr),o.tr(pp),y)]
    def cross(v,w,k):
        return sum(u*w[(i+k)%37]for i,u in enumerate(v))
    c=0
    for k,l in enumerate(orbit):
        j=6 if not k else l%6
        z=cross(P,R,k)
        assert z==cross(R,P,k)
        assert d[j]==167*(k==0)-cross(R,R,k)-cross(P,P,k)+z
        assert x[j]*4==668*(k==0)-55-cross(Y,Y,k)
        c+=d[j]
    assert c==(2,-4,8,-10)[q]**2


def expected_parts(book):
    first=o.record()
    for t in TAGS:
        if t.isdigit():
            n=book['v'][int(t)][1][-1]
        else:
            v=first['v'][t][1]
            n=sum(v[8::5])
        for j in range(0,n,5000):
            yield t,j,min(5000,n-j)


def verify():
    book=read()
    assert [[a,b,list(x),list(y)]for a,b,x,y in profiles()]==book['profiles']
    assert Counter((a,b)for a,b,x,y in profiles())=={
        (0,0):5,(0,1):4,(0,2):4,(0,3):4,(1,1):2}
    for g,q,x,y in profiles():
        assert o.pair(x,y)
        if g:
            assert q==1 and x[1::3]==x[2::3]==(1,1,1)
    for i,(b,t) in enumerate(((1,-11),(-2,-11),(0,-9))):
        v=book['v'][i][1]
        assert v[:2]==[i,o.orbit_count((t-b)//3,(222-b*b)//3)]
    for i,(b,t) in enumerate(((-1,2),(2,8),(-1,8),(2,-10),(-1,-10))):
        d=book['d'][i][1]
        assert d[:2]==[i,o.orbit_count((t-b)//3,(167-b*b)//3)]
    for q,(digest,j) in enumerate(book['j'],2):
        assert j[0]==q and j[4]==1777795 and j[-1]==0
        assert sha(('done '+' '.join(map(str,j))+'\n').encode())==digest
    counts=Counter()
    parts=list(expected_parts(book))
    assert len(parts)==len(book['parts'])==48
    for (t,j,n),(label,i,inp,stage,raw,flt,nm,err,num) in zip(parts,book['parts']):
        assert (t,j)==(label,i) and sum(r[2]for r in raw)==n
        c=0
        for q,r,tot,s,*z in raw:
            assert sum(z)==s
            c+=sum(z[3 if r==0 else 2:])
        assert c==nm[0]>=nm[1]>=num
        counts.update(dict(first=n,norm=c,symbol=nm[1],residue=num))
    assert counts['residue']==len(book['keep'])==226
    for line in book['keep']:
        validate_survivor(line)
    # The full character replay also checks every discarded input.
    use=set(ray.primal(book['keep']))
    marks=ray.bind([r for r in vectors() if r[0]in use])
    assert set(marks)==use and all(ray.pass0(ray.item(l),marks)[1]for l in book['keep'])
    print('opposite actions',dict(counts),'survivor primes',len(use))
    for i,rows in enumerate(sign_inputs(book)):
        h=book['sign_cases'][i]
        assert sha(o.inputs(rows))==h['input']
        values=o.sign_records(rows,h['sign'],i+2,False)
        hist=sum(values.values(),Counter())
        assert [hist[k]for k in ('cases','visits','quadratics','nine','even','exact')]==[
            [510,2624039091,3607014,14515,1,0],
            [761,7252289727,9949306,265376,2,0]][i]


def split_lines(data,item):
    assert sha(data)==item[0]
    text=data.decode().splitlines()
    assert list(map(int,text.pop().split()[1:]))==item[1]
    return text


def rows(cache,book):
    old=o.record()
    V={t:split_lines((cache.folder/f'orth-v-{t}'/'out').read_bytes(),old['v'][t]) for t in TAGS[:3]}
    D={f'old{i}':split_lines((cache.folder/f'orth-d-{i}'/'out').read_bytes(),old['d'][i]) for i in range(3)}
    for i in range(3):
        p=cache.job(f'population-r-{i}',[cache.compile('ortho_v'),i,0,10**9,'extra'],stdin=E/'cosines.txt')
        V[str(i)]=split_lines(p.read_bytes(),book['v'][i])
    for i in range(5):
        tags=TAGS[:2] if i==0 else ('0','1') if i<=2 else ('2',)
        wanted=sorted({int(t.split()[-1])for tag in tags for t in V[tag] if i or t.split()[1]=='0'})
        f=cache.folder/f'population-d-{i}.in'
        f.write_bytes(COS+''.join(str(n)+'\n'for n in wanted).encode())
        p=cache.job(f'population-d-{i}',[cache.compile('ortho_d'),i,'extra'],stdin=f)
        D[str(i)]=split_lines(p.read_bytes(),book['d'][i])
    return V,D


def make_index(cache,paths,V,D,book):
    index=cache.folder/'ord3-margins.in'
    with index.open('wb')as f:
        for path in paths:f.write(Path(path).read_bytes())
    p=cache.job('orth-index',[cache.compile('ortho_index')],stdin=index,
                err=b'done 1777795 2631197 1676198\n')
    assert p.stat().st_size==1676198*8
    for q in (2,3):
        v=V[str(q-1)]
        keys={line.split()[-1]for line in v}
        d=[line for line in D[str(2*q-2)]if line.split()[-1] in keys]
        f=cache.folder/f'orth-join-{q}.in'
        with f.open('wb')as g:
            g.write(COS)
            for xs in (v,d):
                g.write((str(len(xs))+'\n').encode())
                g.writelines((line[2:]+'\n').encode()for line in xs)
            g.write(index.read_bytes())
        job=cache.job(f'orth-join-{q}',[cache.compile('ortho_j'),q],stdin=f)
        assert not split_lines(job.read_bytes(),book['j'][q-2])
    return p


def key_files(cache,D):
    files={}
    groups=[('old0','0'),('old1','old2'),('1','2'),('3','4')]
    for label,L in [('01',[0,1]),('2',[2]),('3',[3])]:
        v=[]
        for q in L:
            v.extend(f'{q} {n}\n'for n in sorted(
                {int(t.split()[-1])for key in groups[q] for t in D[key]}))
        f=cache.folder/f'orth-d-keys-{label}.in'
        f.write_text(''.join(v))
        files[label]=f
    return files


def chunk(v):
    return COS+(str(len(v))+'\n'+''.join(line[2:]+'\n'for line in v)).encode()


def replay_blocks(cache,index,V,D,book):
    files=key_files(cache,D)
    for tag,j,source,expected,rows,digest,nm,errors,count in book['parts']:
        name=f'orth-factor-{tag}-{j}'
        keys=files['01' if not tag.isdigit() else '3' if tag=='2' else '2']
        f=cache.folder/(name+'.in')
        f.write_bytes(chunk(V[tag][j:j+5000]))
        assert sha(f.read_bytes())==source
        p=cache.job(name,[cache.compile('ortho_norm'),int(tag.isdigit()),keys],stdin=f,sources=[keys])
        assert sha(p.read_bytes())==expected
        q=cache.job(f'orth-symbol-{tag}-{j}',[cache.compile('ortho_filter'),index,keys,p],
                    stdin=E/'cosines.txt',sources=[index,keys,p],err=None)
        assert sha(q.read_bytes())==digest and sha((q.parent/'err').read_bytes())==errors
        yield q


def replay_residues(book,files):
    marks=ray.bind(vectors())
    needed=set()
    passing=[]
    counts=Counter()
    assert len(files)==len(book['parts'])
    for path,record in zip(files,book['parts']):
        raw=path.read_bytes()
        assert sha(raw)==record[5]
        data=raw.decode().splitlines()
        assert list(map(int,data.pop().split()[1:]))==record[6]
        counts.update(int(s.split()[1])for s in data)
        needed.update(ray.primal(data))
        section=[s for s in data if ray.pass0(ray.item(s),marks)[1]]
        assert len(section)==record[-1]
        passing+=section
    assert set(marks)==needed and passing==book['keep']
    assert [counts[i] for i in range(4)]==[9107,34624,18714,6692]


def replay(cache,paths):
    # Requires the earlier order-three lists. Replay.job authenticates
    # and reuses them if a previous invocation already produced them.
    book=read()
    V,D=rows(cache,book)
    index=make_index(cache,paths,V,D,book)
    files=list(replay_blocks(cache,index,V,D,book))
    replay_residues(book,files)
    for i,entries in enumerate(sign_inputs(book)):
        o.replay_signs(cache,entries,book['sign_cases'][i]['sign'],i+2)


if __name__=='__main__':verify()
