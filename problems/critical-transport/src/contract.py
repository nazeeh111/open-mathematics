"""Run independent open and vacuum partitions. Output each completed task promptly."""
import csv,sys,subprocess,math
from geometry import contract_input,CASES
def solve(requests):
    with subprocess.Popen(['build/frontier'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as p:
        for line in requests:
            print(line,file=p.stdin,flush=True)
            z,d,f,N=p.stdout.readline().split()
            yield float(z),float(d),float(f),int(N)
        p.stdin.close()
        if p.wait()!=0: raise RuntimeError('frontier computation failed')

def contract(lo,hi,ns,moments=0,cases=CASES):
    jobs=[(k,c,n,s) for k in range(lo,hi+1) for s in (0,1) for n in ns if s or n!=0 for c in cases]
    vals=solve(contract_input(k,c,n,source=s,mode=moments) for k,c,n,s in jobs)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k case n states chord vacuum F ratio open_length vacuum_length open_var vacuum_var'.split())
    empty={}
    def summarize(z,d,f,N):
        return (z,d/z,f/z-(d/z)**2)
    for (k,c,n,s),value in zip(jobs,vals,strict=True):
        if not s:
            empty[k,c,n]=summarize(*value)
            continue
        v,mu0,s20=empty.get((k,c,n),(1,0,0))
        z,mu,s2=summarize(*value)
        F=z/v
        if c=='full': D=F
        out.writerow([k,c,n,value[-1],z,v,F,F/D,*([mu,mu0,s2,s20] if moments else ['']*4)])
        sys.stdout.flush()
if __name__=='__main__':
    contract(int(sys.argv[1]),int(sys.argv[2]),[float(s) for s in sys.argv[3].split(',')],int(sys.argv[4]))
