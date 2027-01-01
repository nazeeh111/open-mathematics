import subprocess,sys,csv,math
class Engine:
    def __enter__(self):
        self.p=subprocess.Popen(['build/strip'],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        return self
    def run(self,m,legs,n,x=0,tol=1e-10,it=300):
        print(m,legs,n,x,tol,it,file=self.p.stdin,flush=True)
        r=self.p.stdout.readline().split()
        assert len(r)==10,r
        return list(map(float,r))
    def __exit__(self,*args):
        self.p.stdin.close()
        if self.p.wait()!=0: raise RuntimeError("strip solver failed")
def spectrum(M):
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('m legs n x states iterations low high active smallest'.split())
    with Engine() as eng:
        for m in range(4,M+1):
            for l in range(4):
                for n in (0,.5,1,1.5,2):
                    out.writerow(eng.run(m,l,n))
                    sys.stdout.flush()
def read(path='results/spectrum.csv'):
    return {(int(float(r['m'])),int(float(r['legs'])),float(r['n'])):(float(r['low'])+float(r['high']))/2 for r in csv.DictReader(open(path))}
def compare():
    d=read()
    C=math.sqrt(3)*math.pi
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('m n legs gap h_raw h_difference h_theory c_raw c_theory'.split())
    for (m,l,n),v in d.items():
        if m<6 or not l:continue
        g=1+math.acos(n/2)/math.pi
        gap=math.log(d[m,0,n]/v)
        prev=math.log(d[m-1,0,n]/d[m-1,l,n])
        ca=12*(m-1)**3/C*math.log(d[m,0,n]*d[m-2,0,n]/d[m-1,0,n]**2)
        out.writerow([m,n,l,gap,m*gap/C,1/(1/gap-1/prev)/C,g*l*l/4+(g-1)*l/2,ca,1-6*(g-1)**2/g])
if __name__=='__main__':
    if sys.argv[1]=='measure':spectrum(int(sys.argv[2]))
    else:compare()
