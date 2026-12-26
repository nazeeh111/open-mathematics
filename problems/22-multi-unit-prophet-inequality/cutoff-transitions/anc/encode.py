"""Print the integer inference proofs or compare them to the local sources."""
from pathlib import Path
from runpy import run_path
import sys

folder=Path(__file__).parent
lo=run_path(str(folder/"lower.py"))
hi=run_path(str(folder/"upper.py"))
need=hi["require"]
S=10**12
D=4*10**6
T=10**6


def pair(m):
    if m==32:
        L,K,p=9,6,4*175970
    elif m==37:
        L,K,p=10,7,4*158450
    else:
        raise ValueError(m)
    records={0:(0,0,0,0),1:(1,0,S,0)}
    rows=[]
    scale=T**m
    def line(j,b,y):
        if j==0:
            return 0
        if b==0:
            return 1
        h=L if j==2 else K
        a=p if b<h else 0 if b>h else (1 if j==2 else 3)*(p//4)
        if D*y<(D-a)*S:
            return 0
        # A tangent chosen at the proposed incoming point.
        low,high=0,T
        while high-low>1:
            t=(low+high)//2
            if S*(a*m*T*t**(m-1)+(D-a)*(scale+(m-1)*t**m))<=D*y*scale:
                low=t
            else:
                high=t
        t=low
        i1=line(j-1,b,S*m*T*t**(m-1)//scale) if a else 0
        i2=line(j,b-1,S*(m-1)*t**m//scale)
        if not i2:
            return 0
        _,_,u,A=records[i1]
        _,_,v,B=records[i2]
        if a:
            x=min(v,(a*T*u+(D-a)*t*v)//(a*T+(D-a)*t))
        else:
            x=v
        C=-(-((a*A+(D-a)*(B+x))*scale+(D-a)*(v-x)*t**m)//(D*scale))
        if x*y<=S*C:
            return 0
        i=len(records)
        rows.append((i,j,b,x,C,i1,i2,t,a))
        records[i]=(j,b,x,C)
        return i
    root=line(2,L,L*S)
    need(root>=2,"last line")
    used={root}
    for i,_,_,_,_,l,r,_,_ in reversed(rows):
        if i in used:
            used.update((l,r))
    return p,[u for u in rows if u[0] in used]


def deductions(k,m):
    if k==2:
        return pair(m)
    for row in (folder/"groups.txt").read_text().splitlines():
        i,r,n,R,L,p=map(int,row.split())
        if i==k and r==n==m:
            return 4*p,[t+(4*p,) for t in lo["vertices"](m,p,L,R)]
    raise ValueError("missing lower table")


def minor(k,m):
    p,rows=deductions(k,m)
    title=f"tree{k}_{m}"
    names={1:".last"}
    known={0:(0,0,0,0),1:(1,0,S,0)}
    for i,j,b,x,C,l,r,t,a in rows:
        g,d,u,A=known[l]
        h,e,v,B=known[r]
        need((not l or d==b) and (not r or e+1==b),"rejection budget")
        need(g+1<=j and h<=j and 0<=a<=p<D,"selection budget")
        need(0<=x<=v and a*T*(x-u)<=(D-a)*t*(v-x),"slope")
        need((D*C-a*A-(D-a)*(B+x))*T**m>=(D-a)*(v-x)*t**m,"intercept")
        left=names[l] if l else "(.zero _)"
        right=names[r] if r else "(.zero _)"
        name=title if i==rows[-1][0] else f"{title}_{i}"
        scope="" if i==rows[-1][0] else "private "
        yield (f"{scope}theorem {name} : Good {m} {p} {j} {b} {x} {C} :=\n"
               f"  .step {a} {t} {left} {right} (by decide +kernel)\n")
        names[i]=name
        known[i]=(j,b,x,C)


def lines():
    for idx,cases in enumerate((((2,32),(2,37)),((4,15),),((4,16),),((4,17),),((5,17),))):
        section=["import Prophet58.BoundaryGrid\n",
                 "namespace Prophet58.Boundary\n"]
        for k,m in cases:
            section.extend(minor(k,m))
        section.append("end Prophet58.Boundary\n")
        yield "BoundaryLines"+str(idx),"\n".join(section)

def data(m,R,a,g,cols):
    pack=hi["pack"]
    words=",\n    ".join(hex(pack(v)) for v in cols)
    return f"  ⟨{m-1}, {R}, {a}, {a},\n   {hex(pack(g))},\n   [{words}]⟩"


def paid():
    g,cols,z,w=hi["paid"]()
    yield "BoundaryDebit", """import Prophet58.MarginOffer

namespace Prophet58.Margin.Offer

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

def single : Affine.Grid.Data :=
""" + data(17,12,340000,g,cols) + """

theorem debit17 : check 4 15 5 410000 300 364000000000 single = true := by
  decide +kernel

end Prophet58.Margin.Offer
"""


def boards():
    modules=[]
    names={}
    base="""import Prophet58.BoundaryBoard

namespace Prophet58.Affine.Grid

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536
"""
    buf=base
    total=0
    for i,(l,k,m,R,q) in enumerate(hi["input_rows"]()):
        work=(m-1)*((m-1)*R+1)
        if total and total+work>18800:
            modules.append(f"BoundaryTable{len(modules):02}")
            yield modules[-1],buf+"\nend Prophet58.Affine.Grid\n"
            buf,total=base,0
        total+=work
        jumps,columns,z,h,d,c=hi["certify"](l,k,m,R,q)
        name=f"table{i:02}"
        buf+=f"""
private def {name} : Data :=
{data(m,R,q,jumps,columns)}

theorem {name}_block : Block {m} {l} {k} :=
  interval (h:={h}) (d:={d}) (z:={c}) (u:={name}) (by decide +kernel)
"""
        names.setdefault(m,[]).append(name+"_block")
    modules.append(f"BoundaryTable{len(modules):02}")
    yield modules[-1],buf+"\nend Prophet58.Affine.Grid\n"
    header="".join("import Prophet58."+s+"\n" for s in modules)
    text=header+"\nnamespace Prophet58.Affine.Grid\n"
    for m,first in [(13,4),(14,4),(15,5),(16,5),(17,6)]:
        proof=names[m][-1]
        for sub in reversed(names[m][:-1]):
            proof=f"append_block {sub} (\n    {proof})"
        text+=f"\ntheorem band{m} : Block {m} {first} {44*m-1} :=\n  {proof}\n"
    yield "BoundaryBands",text+"\nend Prophet58.Affine.Grid\n"


def render():
    yield from lines()
    yield from paid()
    yield from boards()


def check(root):
    checked=set()
    for name,s in render():
        f=root/(name+".lean")
        need(name not in checked and f.read_bytes()==s.encode(),"source "+name)
        checked.add(name)
    for prefix in ("BoundaryLines","BoundaryTable"):
        need({f.stem for f in root.glob(prefix+"*.lean")}==
             {n for n in checked if n.startswith(prefix)},"generated inventory")
    print("Matched",len(checked),"generated Lean modules")


if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Usage: python3 -I -B encode.py lean/Prophet58")
    check(Path(sys.argv[1]))
