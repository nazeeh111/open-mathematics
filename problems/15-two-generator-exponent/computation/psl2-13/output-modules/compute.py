"""Exact H1/Ext1 calculations and twelve norm-zero PSL2(13) modules.

Standard library only. Run compute.py to regenerate modules.json and output.txt;
run verify.py for independent all-Cayley-edge checks of the saved matrices.
Right modules; ext_a_b has submodule L_b and quotient L_a.
"""
import json
from math import comb
from pathlib import Path

ROOT=Path(__file__).resolve().parent
P=13
SIMPLE_LABELS=(0,2,4,6,8,10)
PRESENTATION=json.loads((ROOT/'presentation.json').read_text())
GENERATORS=PRESENTATION['generators']
INVERSES=[[1,12,0,1],[1,0,12,1]]


def identity(n):return [[int(i==j) for j in range(n)] for i in range(n)]

def mm(a,b):
    columns=list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col))%P for col in columns] for row in a]

def sym(a,g):
    x,y,z,w=g;out=[]
    for j in range(a+1):
        row=[0]*(a+1)
        for r in range(a-j+1):
            for s in range(j+1):
                row[r+s]=(row[r+s]+comb(a-j,r)*pow(x,a-j-r,P)*pow(y,r,P)
                          *comb(j,s)*pow(z,j-s,P)*pow(w,s,P))%P
        out.append(row)
    return out


class Basis:
    def __init__(self,width):self.width=width;self.rows={}
    def reduce(self,v):
        v=[x%P for x in v]
        for k in sorted(self.rows,reverse=True):
            if v[k]:
                scale=v[k];v=[(x-scale*y)%P for x,y in zip(v,self.rows[k])]
        return v
    def insert(self,v):
        v=self.reduce(v)
        if not any(v):return False
        k=max(i for i,x in enumerate(v) if x);scale=pow(v[k],-1,P)
        self.rows[k]=[x*scale%P for x in v];return True
    def nullspace(self):
        out=[]
        for free in range(self.width):
            if free in self.rows:continue
            v=[0]*self.width;v[free]=1
            for k in sorted(self.rows):v[k]=-sum(x*y for x,y in zip(self.rows[k],v))%P
            out.append(v)
        return out


def h1(actions,inverses):
    """Cocycle equations in the two unknown generator values (2d entries)."""
    d=len(actions[0]);equations=Basis(2*d)
    letter_actions={1:actions[0],2:actions[1],-1:inverses[0],-2:inverses[1]}
    increments={}
    for t in range(2):
        positive=[[0]*d for _ in range(2*d)]
        for j in range(d):positive[t*d+j][j]=1
        increments[t+1]=positive
        increments[-t-1]=[[(-x)%P for x in row] for row in mm(positive,inverses[t])]
    for word in PRESENTATION['relators']:
        value=[[0]*d for _ in range(2*d)];action=identity(d)
        for letter in word:
            value=mm(value,letter_actions[letter]);inc=increments[letter]
            value=[[(x+y)%P for x,y in zip(row,other)] for row,other in zip(value,inc)]
            action=mm(action,letter_actions[letter])
        assert action==identity(d)
        for j in range(d):equations.insert([row[j] for row in value])
    kernel=equations.nullspace();principal=Basis(2*d)
    for i in range(d):
        v=[actions[t][i][j]-int(i==j) for t in range(2) for j in range(d)]
        assert not any(sum(x*y for x,y in zip(v,row))%P for row in equations.rows.values())
        principal.insert(v)
    quotient=Basis(2*d)
    for v in principal.rows.values():quotient.insert(v)
    classes=[]
    for v in kernel:
        if quotient.insert(v):classes.append(v)
    return {'dimension':d,'z1':len(kernel),'b1':len(principal.rows),'h1':len(classes)},classes


def hom_actions(a,b,matrices):
    """C→R_a(g)^−1 C R_b(g), flattened source-row then target-column."""
    ans=[]
    for g in matrices:
        inv=[g[3],-g[1]%P,-g[2]%P,g[0]]
        left=sym(a,inv);right=sym(b,g)
        ans.append([[left[i][k]*right[l][j]%P
                     for i in range(a+1) for j in range(b+1)]
                    for k in range(a+1) for l in range(b+1)])
    return ans


def extension(a,b,cocycle):
    d=(a+1)*(b+1);result=[]
    for t,g in enumerate(GENERATORS):
        ra=sym(a,g);rb=sym(b,g)
        c=[cocycle[t*d+i*(b+1):t*d+(i+1)*(b+1)] for i in range(a+1)]
        lower=mm(ra,c);matrix=[[0]*12 for _ in range(12)]
        for i in range(b+1):matrix[i][:b+1]=rb[i]
        for i in range(a+1):
            matrix[b+1+i][:b+1]=lower[i]
            matrix[b+1+i][b+1:]=ra[i]
        result.append(matrix)
    return result


def main():
    report=[];modules=[];simple_dims={};ext_dims={};ext_classes={}
    for a in SIMPLE_LABELS:
        actions=[sym(a,g) for g in GENERATORS]
        dims,_=h1(actions,[sym(a,g) for g in INVERSES]);simple_dims[a]=dims['h1']
        assert dims['h1']==int(a==10)
        report.append('H1 L_%d: dim=%d Z1=%d B1=%d H1=%d'%(a,dims['dimension'],dims['z1'],dims['b1'],dims['h1']))
        modules.append({'name':'simple_%d'%a,'kind':'simple','highest_weight':a,
                        'dimension':a+1,'generators':actions})
    for a in SIMPLE_LABELS:
        for b in SIMPLE_LABELS:
            if a>b or a+b>10:continue
            dims,classes=h1(hom_actions(a,b,GENERATORS),hom_actions(a,b,INVERSES))
            expected=int(a+b==10)
            assert dims['h1']==expected
            # Clebsch–Gordan gives the same answer independently from simple H1.
            assert dims['h1']==sum(simple_dims[a+b-2*j] for j in range(min(a,b)+1))
            ext_dims[a,b]=dims['h1']
            report.append('Ext1 L_%d,L_%d: Homdim=%d Z1=%d B1=%d Ext1=%d'%(a,b,dims['dimension'],dims['z1'],dims['b1'],dims['h1']))
            if expected:ext_classes[a,b]=classes[0]
    for a in SIMPLE_LABELS:
        b=10-a
        # Compute each orientation directly, rather than identifying dual extensions.
        dims,classes=h1(hom_actions(a,b,GENERATORS),hom_actions(a,b,INVERSES))
        assert dims['h1']==1
        modules.append({'name':'ext_%d_%d'%(a,b),'kind':'extension','submodule':b,
                        'quotient':a,'dimension':12,'cocycle':classes[0],
                        'generators':extension(a,b,classes[0])})
    artifact={'field':13,'group':'PSL2(13)','convention':'row modules; ext_a_b has submodule L_b and quotient L_a',
              'presentation':'presentation.json','modules':modules}
    (ROOT/'modules.json').write_text(json.dumps(artifact,indent=2)+'\n')
    report.append('Exported six simples and six nonsplit extensions.')
    (ROOT/'output.txt').write_text('\n'.join(report)+'\n')
    print('\n'.join(report))

if __name__=='__main__':main()
