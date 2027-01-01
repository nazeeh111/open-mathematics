"""Use a diagonal projection for the reversal events, including ones absent in the gallery."""
import csv,json,math,subprocess,sys
from field import decode
from word_layout import request,geometry
from side_layout import targets
from side_paths import event
def main():
    W=list(csv.DictReader(open('results/words.csv')))
    S=list(csv.DictReader(open('results/side_laws.csv')))
    out=[]
    for k,j,s in [(k,0,'primary') for k in [4,6,8]]+[(8,j,'edge') for j in [-1,0,1]]:
        _,l,h=next(c for c in targets(k) if c[0]==s)
        g,a,b=geometry(k,j,0)
        job=request(k,j,0).split();job[7]='1'
        ans=subprocess.check_output(['build/field',str(l),str(h),'1'],input=' '.join(job)+'\n',text=True).splitlines()
        assert len(ans)==2
        z=float(ans[0].split()[0])
        path=decode(ans[1],g,a,b,4*k-1)
        assert event(path,k,l,h)==1
        norm=math.fsum(float(r['mass']) for r in W if int(r['k'])==k and int(r['shift'])==j)
        exp=next(float(r['polymer']) for r in S if r['k']==str(k) and r['shift']==str(j) and r['pair']==s and r['outcome']=='1')
        assert abs(z/(exp*norm)-1)<1e-10
        print('conditional',k,j,s,z/norm,exp,file=sys.stderr,flush=True)
        out.append(dict(k=k,shift=j,pair=s,code=1,path=path,mass=z,probability=z/norm))
    print(json.dumps(out,separators=(',',':')))
if __name__=='__main__':main()
