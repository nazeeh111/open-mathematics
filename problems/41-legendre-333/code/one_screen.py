"""Check the moving-ideal table for the single sign action."""
from hashlib import sha256
from functools import cache
import json
import one_charges as ch
import one_cases as cases
import one_moving as moving
import one_periods as periods
import one_quad as quad
from quartic import prime

if not __debug__:
    raise SystemExit('Enable assertions.')

E=cases.E
BOOK='bc68c69ce37de97d3ad35a6707bbdc3db41582df9613c01e1c0fbe4e63c77de1'


def sha(b):return sha256(b).hexdigest()
def text(x):return json.dumps(x,separators=(',',':')).encode()+b'\n'


def needed(rows):
    ordinary=set()
    extension=set()
    for z in rows:
        if z.startswith(b'done '):break
        fields=z.split()
        ps=[int(k) for k in fields[4:]]
        # In a mixed splitting, ignore the preliminary indicator.
        allow=int(fields[1]) or {q%3 for q in ps if q%37==1}=={1,2}
        for p in ps:
            if (allow and p%37==1) or p%111 in (1,73):ordinary.add(p)
            if (p*p+1)%37==0:extension.add(p)
    return ordinary,extension


def audit_mixed(tag,inputs,mixed):
    """Count the effect of ignoring the preliminary l flag in a mixed splitting."""
    restored={}
    for line in inputs:
        if line.startswith(b'done '):break
        row=line.split()
        if row[1]!=b'0':continue
        if {p%3 for z in row[4:]if (p:=int(z))%37==1}=={1,2}:
            restored[row[0]]=row[4:]
    changed=[]
    broad=[]
    for line in mixed:
        q=line.split()
        if q[0] not in restored or not int(q[2]):continue
        if int(q[2])!=(1<<37)-1:
            changed.append(q[0])
            continue
        # The former rule already returned all residues in these cases.
        # The degree-two root with trace 7 at 73 gives two zeros for
        # the total multiplicity three. This test is independent of l.
        assert int(q[1])==1 and restored[q[0]].count(b'73')==3
        w=periods.unpack(tag,int(q[0]))
        t=[2,7]
        for i in range(36):t.append((7*t[-1]-t[-2])%73)
        assert t[37]==2
        zero=sum((w[0]+sum(w[i]*t[(i<<j)%37] for i in range(1,19)))%73==0
                 for j in range(6))
        assert zero==2
        broad.append(q[0])
    expected=[(3508,11),(4053,10),(4622,3),(5510,2),(3311,34),(5574,2)]
    assert (len(restored),len(changed))==expected[tag]
    assert len(broad)==(4 if tag==4 else 0)
    return changed


def symbolic(primes):
    return ''.join(f'{p}\n' for p in primes).encode()


def describe(rows):
    return [*map(int,rows.splitlines()[-1].split()[1:]),sha(rows)]


@cache
def book():
    b=(E/'one-moving.json').read_bytes()
    assert sha(b)==BOOK
    return json.loads(b)


@cache
def constants():
    check=book()
    f=E/'one-periods.txt'
    assert sha(f.read_bytes())==check['periods']
    v=periods.read(f)
    assert len(v)==5557
    return v


@cache
def vectors():
    data=(E/'one-vectors.json').read_bytes()
    assert sha(data)==book()['vectors']
    return json.loads(data)


def verify():
    data=cases.read()
    ref=book()
    constants()
    assert len(vectors())==2405
    all_log=moving.vector_table(vectors())
    for p,d,v in vectors():
        prime(p)
        assert len(v)==37 and 0<d<37
        all_log(p)
    assert len(ref['entries'])==6
    counts=[]
    for k,(table,record)in enumerate(zip(data['moving'],ref['entries'])):
        a,t,x,y,z,u,n=record['target'][:-1]
        assert k==a and t>=x>=y>=z>=u>=n
        assert record['mixed'][0]==n
        assert record['joined'][0]==k
        assert record['joined'][1]<=x
        assert len(table)==record['kept'] and record['digest']==sha(text(table))
        assert n>=record['nonempty']>=record['reduced'][0]
        assert sum(record['joined'][2:-1])>=record['reduced'][1]>=sum(record['records'].values())
        for key,opts in table:
            a,b=cases.decode(key)
            d=[(a[i]-b[i])//2 for i in range(13)]
            v=[d[12]]+periods.word(d[:12])[1:]
            w=cases.o.corr(v)
            active=moving.ray.active(tuple(-w[1<<i]for i in range(6))+(167-w[0],))
            for Y,P in opts:
                total=0
                for fac,row in [(-2,Y),(1,P)]:
                    alpha=0
                    for p,h,x0,x1,x2 in row:
                        assert x0+x1+x2==0 and h in (1,2,4,8,16,32)
                        if row is P and p%3==2:assert x0%2==x1%2==0
                        alpha+=ch.t.kappa(p)*pow(h,31,37)*(10*x0-26*x2)
                        total+=fac*ch.ray(p)*pow(h,17,37)*(26*x0-10*x2)
                    assert alpha%37==0
                if all(active):assert total%37==0
                y=moving.fingerprint(Y,all_log)
                r=moving.fingerprint(P,all_log)
                assert all((2*i-j)%19==0 or not b for i,j,b in zip(y,r,active))
        counts.append(len(table))
    assert counts==[1036,669,679,269,1024,1014]
    print('Intermediate moving projection table',counts,flush=True)


def split_symbols(state,inputs):
    ordinary=set()
    extension=set()
    for f in inputs:
        with f.open('rb')as raw:
            a,b=needed(raw)
        ordinary.update(a)
        extension.update(b)
    keys=sorted(ordinary)
    info=book()['symbols']
    assert len(keys)==info[0] and sha(symbolic(keys))==info[1]
    data=state.folder/'one-symbols.txt'
    stamp=sha256()
    with data.open('wb')as f:
        for start in range(0,len(keys),2000):
            name='one-symbols-'+str(start)
            h=state.folder/(name+'.in')
            h.write_bytes(symbolic(keys[start:start+2000]))
            u=state.job(name,[state.compile('symbols')],stdin=h).read_bytes()
            f.write(u)
            stamp.update(u)
    assert stamp.hexdigest()==info[2]
    out=state.folder/'one-quadratic.txt'
    raw=''.join(quad.label(p)for p in sorted(extension)).encode()
    assert [len(extension),sha(raw)]==book()['quadratic']
    out.write_bytes(raw)
    return data,out


def finish(tag,joined,targets,cert,log):
    rows=sorted(joined.splitlines(keepends=True)[:-1])
    keys={int(z.split()[3])for z in rows}
    ps=moving.load_primes(targets,keys)
    values=list(periods.reduce_rows(tag,(s.decode()for s in rows),ps,cert))
    stats=[len(keys),len(values),sha(''.join(values).encode())]
    table,final=moving.assemble(tag,values,ps,log)
    return stats,table,final


def replay(state,paths):
    data=cases.read()
    ref=book()
    assert len(paths)==13
    cert=constants()
    log=moving.vector_table(vectors())
    x=state.folder/'one-charges.txt'
    b=ch.charges()
    assert sha(b)==ref['charges']
    x.write_bytes(b)
    inputs=[]
    for i,r in enumerate(ref['entries']):
        z=state.job(f'one-target-{i}',[state.compile('one_target'),i],stdin=E/'cosines.txt')
        assert describe(z.read_bytes())==r['target']
        inputs.append(z)
    u,v=split_symbols(state,inputs)
    for i,r in enumerate(ref['entries']):
        mixed=state.job(f'one-mixed-{i}',[state.compile('one_mixed'),u,v,periods.MASS[i]],
                        sources=[u,v],stdin=inputs[i])
        assert describe(mixed.read_bytes())==r['mixed']
        assert mixed.read_bytes().count(b'\n')==r['nonempty']+1
        with inputs[i].open('rb')as f,mixed.open('rb')as g:
            audit_mixed(i,f,g)
        raw=state.job(f'one-join-{i}',[state.compile('one_join'),i,mixed,x,*paths],
                      sources=[mixed,x,*paths],stdin=E/'cosines.txt').read_bytes()
        assert describe(raw)==r['joined']
        with inputs[i].open('rb')as f:
            a,table,final=finish(i,raw,f,cert,log)
        assert a==r['reduced'] and final==r['records']
        assert text(table)==text(data['moving'][i])
        print('Verified moving projection list',i,len(table),flush=True)


if __name__=='__main__':verify()
