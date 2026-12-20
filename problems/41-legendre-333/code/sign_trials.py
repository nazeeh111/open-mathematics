"""Audit every full pair from a set of exchange Monte Carlo trials."""
import sys
import subprocess
import sign_temper as s
if not __debug__:raise SystemExit('Run with assertions enabled.')


def verify():
    b=(s.E/'sign-trials.txt').read_bytes()
    assert s.digest(b)=='46df362ebe5fbfd1d315870b8812466ceb26de3398e269acbd71a7467b12e0d1'
    lines=b.splitlines(keepends=True)
    assert len(lines)==120
    trials=list(s.jobs(0,40,4400))[2:]
    results=[]
    for spec,i in zip(trials,range(0,120,3),strict=True):
        n,t,v,r,m,w,lo,hi,k=spec
        start=s.initial(n,t,v,k)
        raw=b''.join(lines[i:i+3])
        row,score,report=s.parse(raw,start,n,t,k)
        assert int(lines[i].split()[4])==r*m*w and not report['accepted']
        results.append((score,k))
    assert min(results)==([370,240,5],47500102)
    print('Sign trials',len(results),'best energy, failed lags, max error, seed',min(results))


def repair(exe):
    for n in (9,37):
        pair=s.positive(n)
        v=pair[0]
        j=next(i for i in range(n)if v[i]!=v[0])
        v[0],v[j]=v[j],v[0]
        assert not s.independent(pair,n)[1]['accepted']
        # With no random sweeps the exhaustive descent still runs.
        args=(n,1,2,0,100,1,50,9226+n)
        msg=' '.join(map(str,args))+'\n'+'\n'.join(map(s.signs,pair))+'\n'
        output=subprocess.check_output([exe],input=msg.encode()).decode()
        meta,*rows=output.splitlines()
        assert meta.split()[-1]=='0'
        assert len(rows)==2 and all(len(x)==n and set(x)<={'+','-'}for x in rows)
        restored=[[1 if x=='+'else -1 for x in a]for a in rows]
        assert restored!=pair and s.independent(restored,n)[1]['accepted']
        print('Repaired sign control',n)


if __name__=='__main__':
    verify()
    if len(sys.argv)==2:repair(sys.argv[1])
