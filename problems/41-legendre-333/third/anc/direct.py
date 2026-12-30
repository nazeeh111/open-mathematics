"""Compare all final sign words with a second direct integer lag routine."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import argparse,subprocess
import lift,few
if not __debug__:raise RuntimeError('Enable assertions.')
def direct(root,cache,workers,output):
    exe=lift.compile_one(root,'lags')
    for k in ('weights','ternary'):lift.compile_one(root,k)
    answers=[]
    counts=Counter()
    def emit(group,P):
        def string(x):return ''.join('+'if j==1 else'-'for j in lift.decode(x))
        x,y=P
        counts[group]+=1
        label=group+'-'+str(counts[group])
        answers.append((label,x,y,label+' '+string(x)+' '+string(y)+'\n'))
    for i,pair in enumerate(lift.words()):
        problem=lift.Problem(pair)
        for kind,n,data,v,k,t in lift.polynomials(problem):
            if kind!='fixed':continue
            for code in lift.scan(root,data,n,cache,workers):
                x=problem.signs([0]*problem.m,lift.value(v,k,code),t)
                assert lift.certify(x,pair)
                emit('fixed'+str(i),x)
    assert counts['fixed0']==31 and counts['fixed1']==84
    few.run(root,cache,workers,emit)
    assert len(answers)==7056 and len({(x,y)for name,x,y,s in answers})==7056
    first=Counter()
    best={}
    h=sha256()
    for start in range(0,len(answers),128):
        block=answers[start:start+128]
        raw=''.join(s for name,x,y,s in block)
        lines=subprocess.check_output([exe],input=raw,text=True).splitlines()
        for (name,x,y,s),line in zip(block,lines,strict=True):
            a,*z=line.split()
            assert a==name
            q=list(map(int,z))
            assert len(q)==333 and q[0]==666
            assert q==[lift.lag(x,t)+lift.lag(y,t)for t in range(333)]
            errors=[j for j in range(1,333)if q[j]!=-2]
            assert errors
            key=name.split('-')[0]
            ok=all((q[j]+2)%12==0 for j in range(1,333))
            assert ok==key.startswith('fixed')
            first[key,errors[0]]+=1
            case=int(key[-1]) if ok else few.CASES[int(key[-1])][0]
            for b,w in zip((x,y),lift.words()[case]):
                t=lift.decode(b)
                assert [sum(t[j::111])for j in range(111)]==list(w)
            h.update((s+line+'\n').encode())
            if key not in best or len(errors)<best[key][0]:best[key]=(len(errors),name)
            if output:output.write(s+line+'\n')
    print('Counts',sorted(counts.items()))
    print('First errors',sorted(first.items()))
    print('Fewest failed lags',sorted(best.items()))
    print('Integer comparisons',333*len(answers),h.hexdigest())
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path)
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--output',type=Path,help='optional per-candidate signs and correlations')
    a=p.parse_args()
    if a.cache:a.cache.mkdir(exist_ok=True,parents=True)
    assert a.workers>0
    with TemporaryDirectory()as b:
        if a.output:
            with a.output.open('x')as f:direct(Path(b),a.cache,a.workers,f)
        else:direct(Path(b),a.cache,a.workers,None)
if __name__=='__main__':main()
