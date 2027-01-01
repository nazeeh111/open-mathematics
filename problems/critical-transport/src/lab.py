"""Build a self-contained, offline laboratory with all data checked before packaging."""
import csv,json,math,random
from pathlib import Path
from fractions import Fraction as F
from geometry import layout,graph,CASES
from holdout import rows,graph as other,chart
from sensor_check import expand
from sensor_predict import read as sensors,tile
from collections import defaultdict

def compressed(r,n=8):return round(float(r),n)
def dataset(name):
    return list(csv.DictReader(open('results/'+name+'.csv')))
def verify_path(p,g,a,b):
    assert len(set(p))==len(p) and p[0]==a and p[-1]==b
    assert all(v in g[u] for u,v in zip(p,p[1:]))
def honey():
    database={str(k):{} for k in range(2,9)}
    count=0
    for file in ['fields','shiftfields']:
        for line in open('results/'+file+'.jsonl'):
            r=json.loads(line);k,c=r['k'],r['case']
            item=database[str(k)]
            assert c not in item
            w=4*k-1
            if c in CASES:
                g,a,b=graph(k,c);cuts=layout(k,c)[-1]
            elif c=='shiftbase':
                g,_,_=graph(k,'full');a0,b0=chart(k,'crook')
                a,b=(a0,0),(b0,4*k-1)
                cuts=layout(k,'full')[-1]
            else:
                g,a,b=other(k,c);cuts=list(rows(k,c))
            assert len(r['paths'])==24
            for p in r['paths']:
                verify_path([(v%w,v//w) for v in p],g,a,b)
                count+=1
            s={'occ':[compressed(y,6) for y in r['occupancy']],'paths':r['paths'],'cuts':cuts,
               'a':a[0],'b':b[0]+b[1]*w,'Z':r['Z']}
            assert len(s['occ'])==w*4*k
            for f in ('magnet','walk'):
                if f in r:s[f]=[compressed(y,6) for y in r[f]]
            item[c]=s
    assert count==2184
    for r in dataset('comparison'):
        k,c=r['k'],r['case']
        db=database[k];s=db[c]
        base=db['shiftbase' if c=='crook' else 'full']
        assert (s['a'],s['b'])==(base['a'],base['b'])
        assert abs(s['Z']/base['Z']-float(r['R0']))<1e-10
        for col in ('R0','Rw','R1','walk_pred','spin_pred','mixed_pred','detuned','D_w','D_i'):
            if r[col]:s[col]=float(r[col])
    print('honeycomb paths checked',count)
    return database
def recgeometry(j):
    loc=[]
    def child(T,i,d):
        f=(2**(d-1)-1)/(2**d-1)
        return [[T[i][h]+f*(v[h]-T[i][h]) for h in range(2)] for v in T]
    def fill(level,T):
        if level>0:
            for i in range(3):fill(level-1,child(T,i,level+2))
            return
        t=len(loc)//9
        rot=(17*t+t//5+t//3+2)%3
        for s in range(3):
            ind=(s-rot)%3
            pts=child(T,ind,2)
            loc.extend([pts[(ind+z)%3] for z in range(3)])
    fill(j,[(0.,0.),(1.,0.),(.5,math.sqrt(3)/2)])
    N,edges,a,b=expand(j,F(1))
    adj=defaultdict(set)
    for v,w,u,_ in edges:
        adj[v].add(w);adj[w].add(v)
        assert abs(math.dist(loc[v],loc[w])*(2**(j+2)-1)-1.)<1e-10
    assert len(loc)==N
    return dict(loc=[[compressed(a,6),compressed(b,6)] for a,b in loc],edges=[[e[0],e[1]] for e in edges]),(adj,a,b)
def recsample(j,q,rng):
    U={(0,1):.55,(0,2):.70,(1,2):.83}
    def edge(a,b):return U[tuple(sorted((a,b)))]
    # This is a sample of the depicted graph, independent of the recorded prediction.
    S,_=sensors(); C=float(S[2])
    A=[float(tile(q,S))]
    for _ in range(j):A.append(A[-1]**2*(1+A[-1]))
    def path(level,t,a,b):
        c=3-a-b
        if level>0:
            p=A[level-1]/(1+A[level-1])
            order=[a,c,b] if rng.random()<p else [a,b]
            return sum([path(level-1,t*3+i,order[u-1] if u else i,order[u+1] if u+1<len(order) else i) for u,i in enumerate(order)],[])
        rot=(17*t+t//5+t//3+2)%3
        a,b,c=[(s+rot)%3 for s in (a,b,c)]
        order=[a,c,b] if rng.random()<q*C/(1+q*C) else [a,b]
        vertices=[]
        for u,i in enumerate(order):
            start=0 if u==0 else (order[u-1]-i)%3
            end=0 if u+1==len(order) else (order[u+1]-i)%3
            via=3-start-end
            short=edge(start,end);detour=edge(start,via)*edge(via,end)
            route=[start,via,end] if rng.random()<detour/(detour+short) else [start,end]
            vertices.extend(9*t+3*i+v for v in route)
        return vertices
    return path(j,0,0,1)
def recursive():
    db={};count=0
    check={(int(r['depth']),F(r['q'])):r for r in dataset('sensor_check')}
    data={(int(r['depth']),F(r['q'])):r for r in dataset('sensor_forecasts')}
    for j in range(1,6):
        db[j],test=recgeometry(j)
        db[j]['cases']=[]
        for t,q in enumerate(sorted(q for l,q in check if l==j)):
            V=check[j,q];R=data[j,q]
            for a,b in (('visit_mean','mean'),('avoidance','avoidance'),('chord','chord')):
                assert float(R[a])==float(V[b])
            rng=random.Random(19361+100*j+t)
            paths=[recsample(j,float(q),rng) for _ in range(24)]
            for p in paths:verify_path(p,*test);count+=1
            db[j]['cases'].append(dict(q=float(q),prob=float(V['avoidance']),chord=float(V['chord']),
                    mean=float(V['mean']),raw=V['raw_paths'],paths=paths))
    print('recursive paths checked',count)
    return db
def worddata():
    from word_layout import sizes,shifts,bands,avoid
    F={(int(r['k']),int(r['shift']),int(r['mask'])):r for r in dataset('word_forecasts')}
    A={(int(r['k']),int(r['shift']),int(r['mask'])):r for r in dataset('words')}
    score={(int(r['k']),int(r['shift']),r['channel']):r for r in dataset('word_scores')}
    assert len(F)==len(A)==3072 and len(score)==48
    out={};sites={}
    for k in sizes:
        t=bands(k);out[k]={}
        sites[k]=[t.get((x,y),-1) for y in range(4*k) for x in range(4*k-1)]
        for j in shifts:
            table={key:[float((A if key=='probability' else F)[k,j,i][key]) for i in range(256)] for key in ('walk','magnet','joint','independent','probability')}
            assert all(abs(math.fsum(v)-1)<2e-12 for v in table.values())
            assert min(table['joint'])>0 and min(table['probability'])>=0
            for key in ['walk','magnet','joint','independent']:
                tv=.5*math.fsum(abs(r-s) for r,s in zip(table[key],table['probability']))
                assert abs(tv-float(score[k,j,key]['half_l1']))<2.e-12
                if key!='independent':
                    assert max(abs(z-float(F[k,j,i]['avoid_'+key])) for i,z in enumerate(avoid(table[key])))<2e-12
            out[k][j]=table
    print('pattern outcomes checked',len(A))
    return dict(words=out,sites=sites)

def sidedata():
    from side_layout import targets
    from word_layout import geometry
    L=dataset('side_laws')
    A={(int(r['k']),int(r['shift']),r['pair'],int(r['outcome'])):r for r in L}
    pictures=json.load(open('results/side_paths.json'))
    conditional=json.load(open('results/side_conditioned.json'))
    assert len(A)==len(pictures)==108 and len(conditional)==6
    paths={}
    for v in pictures+conditional:
        k,j,s,t=v['k'],v['shift'],v['pair'],v['code']
        key=(k,j,s,t)
        path=v['path']
        if not path:continue
        g,a,b=geometry(k,j,0);W=4*k-1
        verify_path([(u%W,u//W) for u in path],g,a,b)
        _,l,h=next(p for p in targets(k) if p[0]==s)
        cuts=[v%W for u,v in zip(path,path[1:]) if {u//W,v//W}=={2*k-1,2*k}]
        assert sum((sum(x<2*r for x in cuts)%2)<<i for i,r in enumerate([l,h]))==t
        if 'probability' in v:assert abs(v['probability']-float(A[key]['polymer']))<1e-12
        paths.setdefault(key,path)
    assert set(paths)==set(A)
    ans={}
    for r in dataset('side_scores'):
        k,j,s=int(r['k']),int(r['shift']),r['pair']
        _,l,h=next(p for p in targets(k) if p[0]==s)
        a=ans.setdefault(k,{}).setdefault(j,{})
        assert s not in a
        vals=lambda f:[float(A[k,j,s,t][f]) for t in range(4)]
        a[s]=dict(guess=vals('prediction'),truth=vals('polymer'),base=vals('independent'),
                   neg=int(r['neg_count']),corr=float(r['rho_pred']),real=float(r['rho_true']),
                   paths=[paths[k,j,s,t] for t in range(4)],x=[2*l,2*h])
        for key in ['guess','truth','base']:
            assert abs(math.fsum(a[s][key])-1)<1e-11 and min(a[s][key])>0
    print('two-point illustrations checked',len(paths))
    return ans


def others():
    rows=dataset('sphere_scores')
    sph=[[int(r['d']),int(r['L']),r['rule'],*[float(r[x]) for x in ('a','b','W','H','leading','forecast','z')]] for r in rows]
    assert len(sph)==276
    nest=[{k:float(v) if k!='case' else v for k,v in r.items() if v} for r in dataset('nesting_scores')]
    assert len(nest)==120
    return dict(sphere=sph,nest=nest,sides=sidedata(),**worddata())
def main():
    repo=Path('lab')
    data=dict(rec=recursive(),grid=honey(),**others())
    text=(repo/'lab.html').read_text()
    text=text.replace('/* insert css */',(repo/'lab.css').read_text()).replace('/* insert js */',(repo/'lab.js').read_text().replace('function render(){',(repo/'sides.js').read_text()+'\nfunction render(){'))
    text=text.replace('/* insert data */',json.dumps(data,separators=(',',':'),allow_nan=False))
    assert '/* insert' not in text and '<script src' not in text
    Path('Lab.html').write_text(text)
    print('Lab.html',len(text.encode()),'bytes')
if __name__=='__main__':main()
