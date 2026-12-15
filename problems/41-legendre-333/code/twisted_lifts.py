"""Check the prescribed graph margins at 111 and 9 and all first failures.

Use independent support arithmetic and the actual multiplier orbits.
The full runs also digest the survivor streams before matching them.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path

from lift import check,crt,demand,project
from lift_check import Block,first_bad,E,SIGN


class Moving:
    def __init__(self,x,r,t,g):
        self.options=[]
        self.count=1
        u=(121,232)[g-1]
        fixed=False
        for j in [0]+[pow(2,k,37)for k in range(12)]:
            value=r[crt(t,j)%111]
            z=[]
            for entry in product(SIGN,repeat=3):
                if sum(entry)!=value:continue
                if not j:demand(len(set(entry))==1)
                if t==1 and not fixed and abs(value)==1 and entry[0]!=-value:continue
                positions={crt(t+3*k,j)*pow(u,h,333)%333
                           for k in range(3)if entry[k]<0 for h in range(3)}
                z.append(sum(1<<p for p in positions))
            demand(len(z)in(1,3))
            self.options.append(z)
            self.count*=len(z)
            if abs(value)==1:fixed=True
        demand(fixed and len(set(x[t::3]))==1)

    @cache
    def negative(self,index):
        demand(0<=index<self.count)
        v=0
        for z in reversed(self.options):
            index,i=divmod(index,len(z))
            v|=z[i]
        demand(index==0)
        return v


def groups(data,g):
    out=[]
    check(*data['nine'])
    check(*data['project'])
    for x,r in zip(data['nine'],data['project']):
        demand(project(x,3)==project(r,3))
        demand(all(r[10*i%111]==v for i,v in enumerate(r)))
        b=[Block(x,r,0),Moving(x,r,1,g),Moving(x,r,2,g)]
        out.append(b)
    demand([[q.count for q in v]for v in out]==[[65,59049,19683],[4242,2187,19683]])
    return out


def restore(data,blocks,side,g,code,k=0):
    x=sum(v.negative(i) for v,i in zip(blocks[side],code))
    z=sum(1<<(i*(1+111*k)%333)for i in range(333)if (x>>i)&1)
    signs=[1-2*((z>>i)&1) for i in range(333)]
    u=(121,211)[g-1]
    demand(all(signs[u*i%333]==v for i,v in enumerate(signs)))
    for n in (9,111):
        demand(project(signs,n)==data['nine' if n==9 else 'project'][side])
    return z


def read():
    return json.loads((E/'twisted-lifts.json').read_text())


def inspect(data,case,require_full=True):
    g=case['graph']
    demand(g in (1,2))
    cols=groups(data,g)
    rejected=Counter()
    put=[]
    retained=total=0
    for h in (0,1):
        start=0
        sizes=[v.count for v in cols[h]]
        for item in case['parts'][h]:
            i,j,scanned,n,digest,first,last=item
            demand(start==i<j<=min(sizes))
            demand(prod(sizes)*(j-i)//min(sizes)==scanned)
            demand(0<n<=scanned and len(digest)==64 and int(digest,16)>0)
            for ix in (first,last):
                demand(len(ix)==3 and i<=ix[sizes.index(min(sizes))]<j)
                restore(data,cols,h,g,ix)
            total+=scanned
            retained+=n
            start=j
        if require_full:demand(start==min(sizes))
        put.append(start)
    if require_full:demand(total==258151185837)
    lines=case['report']
    if lines:
        demand(lines[-1]==f'joined {len(lines)//2} accepted 0' and len(lines)%2==1)
        for a,b in zip(lines[:-1:2],lines[1:-1:2]):
            k=int(a.split()[1])
            demand(a==f'relative {k}' and k in range(3))
            tag,*numbers=b.split()
            *codes,s,z=map(int,numbers)
            demand(tag=='reject' and len(codes)==6 and s>=1)
            left=restore(data,cols,0,g,codes[:3])
            right=restore(data,cols,1,g,codes[3:],k)
            demand(first_bad((left,right))==(s,z))
            rejected[k,tuple(codes)]+=1
        demand(max(rejected.values(),default=0)<=1)
    elif require_full:raise ValueError('no join')
    print('coupled lifts',g,'covered',put,'total',total,'retained',retained,'matched',len(rejected))
    return total,retained,len(rejected)


def verify():
    data=read()
    demand([c['graph']for c in data['cases']]==[1,2])
    for c in data['cases']:inspect(data,c)


def scanfile(path,h,sizes,i,j):
    sha=sha256()
    with path.open('rb') as f:
        head=f.readline()
        demand(head.decode().split()==['blocks',str(h),*map(str,sizes)])
        sha.update(head)
        n=0
        for raw in f:
            sha.update(raw)
            if raw.startswith(b'visit '):break
            if not n:first=raw
            n+=1
            last=raw
        demand(not f.read() and n>0)
        scanned=prod(sizes)*(j-i)//min(sizes)
        demand(raw==f'visit {h} {scanned} retained {n}\n'.encode())
    return [i,j,scanned,n,sha.hexdigest(),list(map(int,first.split())),list(map(int,last.split()))]


def input_bytes(data):
    return (E/'cosines.txt').read_bytes()+b''.join(
        (' '.join(map(str,x+r))+'\n').encode()for x,r in zip(data['nine'],data['project']))


def make_join(data,filenames,parts,joined):
    with joined.open('wb')as f:
        f.write(input_bytes(data))
        for group,files in zip(parts,filenames):
            f.write((str(sum(row[3]for row in group))+'\n').encode())
            for p in files:
                with p.open('rb')as r:
                    demand(r.readline().startswith(b'blocks '))
                    for line in r:
                        if line.startswith(b'visit '):break
                        f.write(line)


def report(lines):
    # Both sort orders for an equal key are legitimate.
    demand(len(lines)%2==1)
    return sorted(zip(lines[:-1:2],lines[1:-1:2])),lines[-1]


def replay(state):
    data=read()
    exe=state.compile('full_lifts')
    inp=state.folder/'graph-lifts.in'
    inp.write_bytes(input_bytes(data))
    for c in data['cases']:
        g=c['graph']
        cols=groups(data,g)
        files=[[],[]]
        for h in (0,1):
            sizes=[q.count for q in cols[h]]
            for spec in c['parts'][h]:
                start,last=spec[:2]
                args=[exe,'--graph',g,h,start,last]
                name=f'coupled-{g}-{h}-{start}-{last}'
                z=state.job(name,[*args,0],stdin=inp)
                demand(scanfile(z,h,sizes,start,last)==spec)
                files[h].append(z)
                if g==h==1 and start==0:
                    state.job('coupled-direct',[*args,1],stdin=inp,out=z.read_bytes())
        joined=state.folder/f'graph-join-{g}.in'
        make_join(data,files,c['parts'],joined)
        p=state.job(f'coupled-join-{g}',[exe,'--graph',g,2],stdin=joined)
        demand(report(p.read_text().splitlines())==report(c['report']))


if __name__=='__main__':
    verify()
