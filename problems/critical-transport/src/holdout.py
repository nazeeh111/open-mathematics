import sys,csv,math
from geometry import graph as base_graph
import predict
from contract import solve
FORMS=('full','wall','twowalls','slit','taper','steps','crook')
def rows(k,form):
    w=4*k-1
    for y in range(4*k):
        d=min(y+1,4*k-y)
        l,r={'full':(0,w),'wall':(k,w),'twowalls':(k,w-k),
             'slit':(2*k if d==2*k else 0,w),
             'taper':(max(0,2*d-2*k),w),
             'steps':(k*(d>k//2)+k*(d>3*k//2),w),
             'crook':(k*(y<k)+k*(y<2*k),w-k*(y>=2*k))}[form]
        if form=='crook' and y<k: l-=1 # keep bottom port
        yield l,r

def chart(k,form):
    if form=='crook':
        # Keep bottom and top neighborhoods macroscopic by shifting both endpoints.
        return (2*k-1)+2*(k//2), (2*k-1)-2*(k//2)
    return 2*k-1,2*k-1

def graph(k,form):
    g,_,_=base_graph(k,'full')
    intervals=list(rows(k,form))
    keep={v for v in g if intervals[v[1]][0]<=v[0]<intervals[v[1]][1]}
    a,b=chart(k,form)
    return {v:[u for u in g[v] if u in keep] for v in g if v in keep},(a,0),(b,4*k-1)

def job(k,form,w):
    return ' '.join(map(str,(4*k-1,4*k,*chart(k,form),0,w,1,0,*[z for row in rows(k,form) for z in row])))

def predict_all():
    predict.graph=graph
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k case a_x b_x Rw R1 walk_pred spin_pred mixed_pred exploratory'.split())
    for k in range(2,9):
        reference={}
        for form in FORMS:
            loc=chart(k,form)
            w=predict.green(k,form); m=predict.spin_resolvent(k,form)
            if loc not in reference:
                if form=='full':reference[loc]=w,m
                else:
                    def shifted(k,f):
                        g,_,_=base_graph(k,'full')
                        return g,(loc[0],0),(loc[1],4*k-1)
                    predict.graph=shifted
                    reference[loc]=predict.green(k,'full'),predict.spin_resolvent(k,'full')
                    predict.graph=graph
            wf,mf=reference[loc]
            w/=wf;m/=mf
            assert 0<w<=1 and 0<m<=1
            out.writerow([k,form,*loc,w,m,w**.625,m**1.25,w**.25*m**.75,w**.375*m**.5])
            sys.stdout.flush()

def measure_all():
    jobs=[]; meta=[]
    for k in range(2,9):
        for w in (0,0.42):
            for form in FORMS:
                if form=='crook':
                    vals=job(k,'full',w).split()
                    vals[2:4]=map(str,chart(k,form))
                    jobs.append(' '.join(vals))
                    meta.append((k,'shiftbase',w))
                jobs.append(job(k,form,w))
                meta.append((k,form,w))
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k case weight chord ratio'.split())
    for (k,form,w),(z,d,f,N) in zip(meta,solve(jobs),strict=True):
        if form in ('full','shiftbase'): ref=z
        assert 0<z<=ref
        out.writerow([k,form,w,z,z/ref])
        sys.stdout.flush()
if __name__=='__main__':
    {'predict':predict_all,'measure':measure_all}[sys.argv[1]]()
