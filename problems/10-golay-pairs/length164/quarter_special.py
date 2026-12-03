"""Exact input builder for the exceptional antipodal defect at length164."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from golay_support import product,remainder,inverse,star
from even_factors import quotient

F,G=0x17ce7d,0x1b4e5b
L=82;K=(1<<L)|1;JN=(1<<164)-1


def power(a,n):
    v=1
    for _ in range(n):v=product(v,a)
    return v


def tag(v):
    w=quotient(K,v)
    return product(w,inverse(remainder(w,v),v))


def basis(d,v):
    a=1^(d&1)
    for i in range(L//2):
        if 1^(a>>i&1)^(d>>i&1):a|=1<<(L-1-i)
    s=d^product(K,a);pivots={};free=[]
    for i in range(1,L//2):
        change=product(K,(1<<i)|(1<<(L-1-i)))
        col=remainder(change,v)
        while col:
            bit=(col&-col).bit_length()-1
            if bit not in pivots:pivots[bit]=(col,change);break
            old,delta=pivots[bit];col^=old;change^=delta
        if not col:free.append(change)
    target=remainder(s,v)
    while target:
        bit=(target&-target).bit_length()-1
        if bit not in pivots:return None
        old,delta=pivots[bit];target^=old;s^=delta
    assert s&1 and s^star(s,164)==JN and remainder(s,K)==d
    assert not remainder(s,v) and all(not remainder(x,v) for x in free)
    return s,free


def nested(d,factor):
    high=basis(d,power(factor,3));inner=basis(d,power(factor,4))
    if high is None or inner is None:return None
    base,inside=inner;pivots={};outside=[]
    def add(value):
        while value:
            bit=value.bit_length()-1
            if bit not in pivots:pivots[bit]=value;return True
            value^=pivots[bit]
        return False
    for value in inside:assert add(value)
    for value in high[1]:
        if add(value):outside.append(value)
    assert len(inside)==20 and len(outside)==10
    return base,inside,outside


def inputs(c=(1<<20)|(1<<61)):
    assert c==star(c,L) and all(not remainder(c,a) and remainder(c,power(a,2)) for a in (F,G))
    lines=[];details=[]
    for e in (1,2):
        d=remainder(product(c,tag(power(G,2))^(tag(5) if e==1 else 0)),K)
        t=c^d
        assert d==star(d,L) and t==star(t,L)
        sb=nested(d,F);tb=nested(t,G)
        if sb is None or tb is None:details.append([e,'inconsistent']);continue
        s,si,so=sb;v,ti,to=tb
        P=product(product(power(3,e),power(F,3)),G);Q=quotient(JN,P)
        ss=[s,*si,*so];tt=[v,*ti,*to]
        hs=[quotient(x,P) for x in ss];ks=[quotient(x,Q) for x in tt]
        def residual(a,b,h,k):return product(h,k)^(a&b)
        def compressed(value):
            value=remainder(value,K)
            assert value==star(value,L)
            return value&((1<<41)-1)
        r0=residual(s,v,hs[0],ks[0])
        def deltaS(index):return residual(ss[index],v,hs[index],ks[0])
        def deltaT(index):return residual(s,tt[index],hs[0],ks[index])
        def cross(i,j):return residual(ss[i],tt[j],hs[i],ks[j])
        columns=[compressed(deltaS(i)) for i in range(1,21)]+[compressed(deltaT(j)) for j in range(1,21)]
        linear=[compressed(deltaS(i)) for i in range(21,31)]+[compressed(deltaT(j)) for j in range(21,31)]
        updates=[]
        for bit in range(20):
            updates.append(([0]*20+[compressed(cross(21+bit,j)) for j in range(1,21)]) if bit<10 else
                           ([compressed(cross(i,21+bit-10)) for i in range(1,21)]+[0]*20))
        mixed=[compressed(cross(i,j)) for i in range(21,31) for j in range(21,31)]
        # Crucial affine reduction: every inner-inner mixed term vanishes modK.
        assert all(remainder(cross(i,j),K)==0 for i in range(1,21) for j in range(1,21))
        lines.append(str(e))
        lines.extend(f'{a:x} {h:x}' for a,h in zip(ss,hs))
        lines.extend(f'{b:x} {k:x}' for b,k in zip(tt,ks))
        lines.append(' '.join(f'{x:x}' for x in [compressed(r0),*columns,*linear,*mixed,*[v for row in updates for v in row]]))
        details.append(dict(e=e,outer_variables=20,inner_variables=40))
    return '\n'.join(lines)+'\n',details


def unpack(text):
    lines=iter(text.splitlines())
    for e in lines:
        def rows():
            return [tuple(int(word,16) for word in next(lines).split()) for _ in range(31)]
        left,right=rows(),rows()
        next(lines)
        yield int(e),left,right


def control_section(left,right,step):
    """Construct the full folded equation directly, keeping both halves."""
    from defect_lift import LinearMap
    u=step^(step>>1)
    def selected(values,choice):
        a=h=0
        for j,(v,q) in enumerate(values):
            if choice>>j&1:a^=v;h^=q
        return a,h
    s,h=left[0];t,k=right[0]
    ds,dh=selected(left[21:],u);dt,dk=selected(right[21:],u>>10)
    s^=ds;h^=dh;t^=dt;k^=dk
    def full(a,b,v,w):return product(v,w)^(a&b)
    r=full(s,t,h,k)
    cols=[remainder(full(s^ds,t,h^dh,k)^r,K) for ds,dh in left[1:21]]
    cols += [remainder(full(s,t^dt,h,k^dk)^r,K) for dt,dk in right[1:21]]
    linear=LinearMap(cols)
    v,x=linear.reduce(remainder(r,K))
    if v:return (0,0,0)
    passes=0
    for i in range(1<<len(linear.kernel)):
        if i:x^=linear.kernel[(i&-i).bit_length()-1]
        ds,dh=selected(left[1:21],x);dt,dk=selected(right[1:21],x>>20)
        actual=full(s^ds,t^dt,h^dh,k^dk)
        assert remainder(actual,K)==0
        passes+=int(actual%(1<<64)==0)
    return (1,1<<len(linear.kernel),passes)


def verify(binary):
    import subprocess
    from hashlib import sha256
    def run(blob,*args):
        proc=subprocess.run([str(binary.resolve()),*map(str,args)],input=blob,text=True,
                            capture_output=True,check=True)
        return [list(map(int,line.split())) for line in proc.stderr.splitlines()],proc.stdout
    data,metadata=inputs()
    assert len(metadata)==2
    # Positive control: S=3,T=5 obey the length-four ordinary selector identity.
    # A synthetic injective system in the 40 inner bits retains the zero solution.
    assert product(3,5)==product(15,3&5)
    model=['1','3 1',*['0 0']*30,'5 1',*['0 0']*30]
    model+=[' '.join(f'{v:x}' for v in [0,*[1<<i for i in range(40)],*[0]*920])]
    control,out=run('\n'.join(model)+'\n',0,1)
    assert control==[[1,1,1,1,1]] and out.strip()=='1 0 0'
    chosen=[0,1,65,836,1254,524799,1048575]
    for step in chosen:
        counts,out=run(data,step,step+1)
        for (e,left,right),row in zip(unpack(data),counts,strict=True):
            direct=control_section(left,right,step)
            assert row==[e,1,*direct] and direct[-1]==0
    counts,out=run(data)
    assert counts==[[1,1<<20,1024,1048576,0],[2,1<<20,1024,1051648,0]] and not out
    return {'exceptional_defect_sites':[20,61],'generated_input_sha256':sha256(data.encode()).hexdigest(),
            'positive_control_retained':True,'direct_control_steps':chosen,
            'columns':['scalar_exponent','outer_assignments','consistent','affine_assignments','low64_passes'],
            'counts':counts}


def boundary(binary,weight):
    from itertools import combinations
    from hashlib import sha256
    from subprocess import run
    records=[]
    for sites in combinations(range(41),min(weight//2,41-weight//2)):
        a=sum(1<<i for i in sites)
        if weight>41:a^=(1<<41)-1
        c=a|(star(a,41)<<41)
        if remainder(c,F) and remainder(c,G):continue
        assert c>>41==a
        data,meta=inputs(c)
        assert len(meta)==2 and all(isinstance(v,dict) for v in meta)
        proc=run([str(binary.resolve())],input=data,text=True,capture_output=True,check=True)
        hits=proc.stdout.splitlines()
        counts=[list(map(int,line.split())) for line in proc.stderr.splitlines()]
        assert [row[0] for row in counts]==[1,2] and all(row[1]==1<<20 for row in counts)
        assert sum(row[-1] for row in counts)==len(hits)
        ordinary=[]
        for (e,left,right) in unpack(data):
            for line in hits:
                v,u,x=map(int,line.split())
                if e!=v:continue
                def lift(rows,inner,outer):
                    a,b=rows[0]
                    for i,(m,n) in enumerate(rows[1:]):
                        flag=inner>>i if i<20 else outer>>(i-20)
                        if flag&1:a^=m;b^=n
                    return a,b
                s,h=lift(left,x,u)
                t,k=lift(right,x>>20,u>>10)
                assert (product(h,k)^(s&t))&((1<<64)-1)==0
                if product(h,k)==s&t:
                    ordinary.append([hex(s),hex(t)])
                    assert product(s,t)==product(JN,s&t)
        records.append(dict(weight=weight,low_minority_sites=list(sites),counts=counts,ordinary=ordinary,
                            input_sha256=sha256(data.encode()).hexdigest()))
    assert len(records)==20
    return records


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--verify',type=Path,metavar='BINARY')
    cli.add_argument('--six',type=Path,metavar='BINARY')
    cli.add_argument('--seventy-eight',type=Path,metavar='BINARY')
    args=cli.parse_args()
    if args.six or args.seventy_eight:
        print(json.dumps(boundary(args.six or args.seventy_eight,6 if args.six else 78),indent=2))
    elif args.verify:
        print(json.dumps(verify(args.verify),indent=2))
    else:
        text,details=inputs();print(text,end='');print(json.dumps(details),file=sys.stderr)
