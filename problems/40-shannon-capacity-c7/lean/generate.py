#!/usr/bin/env python3
"""Generate numerical proof terms. The Lean kernel checks their content."""
import sys
import argparse
from pathlib import Path
from collections import defaultdict
from functools import cache
from itertools import accumulate
from math import prod
from io import StringIO

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verify import (SEED, EVEN, ODD, DATA, bits, check, physical, turn,
                    factor, mask, read, ten_words, Grammar)

DEST = Path.cwd()
FLAGS = """open Seven
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
"""

class File:
    def __init__(self, module, scope, imports):
        self.dest = DEST/(module+".lean")
        self.buf = StringIO()
        self.scope = scope
        for dep in imports:
            self("import "+dep)
        self(FLAGS)
        self("namespace "+scope)
    def __call__(self,line):
        print(line, file=self.buf)
    def end(self):
        self("end "+self.scope)
        src = self.buf.getvalue()
        if not self.dest.exists() or self.dest.read_text()!=src:
            self.dest.write_text(src)


def lit(n):
    return f"(nat_lit 0x{n:x})"


def stats(x):
    return "⟨"+",".join(map(str,x))+"⟩"


def pack(ns,b):
    return sum(x << (b*i) for i,x in enumerate(ns))


def table(nums, index="i"):
    def rec(lo,n):
        if n==1:
            return nums[lo]
        t=n//2
        return f"(bif Nat.blt {index} {lo+t} then {rec(lo,t)} else {rec(lo+t,n-t)})"
    return rec(0,len(nums))


def packed(nums):
    b=max(1,max(nums).bit_length())
    return f"readSlot {lit(pack(nums,b))} {b} {(1<<b)-1}"


def holds(out,name,test,n,chunk,start=0):
    def make(tag,lo,n):
        if n<=chunk:
            proof=f"holds_of_all (by decide +kernel)"
        else:
            m=n//2
            t=make(tag+'a',lo,m)
            u=make(tag+'b',lo+m,n-m)
            proof=f"holds_cat (m := {m}) (n := {n-m}) {t} {u}"
        out(f"private theorem {tag} : holds ({test}) {lo} {n} := {proof}")
        return tag
    return make(name,start,n)


def prove_sum(out,layer,values,start=0,limit=128,prefix="n"):
    n=len(values)
    if n<=limit:
        proof="by decide +kernel"
    else:
        m=n//2
        left=prove_sum(out,layer,values[:m],start,limit,prefix+'a')
        right=prove_sum(out,layer,values[m:],start+m,limit,prefix+'b')
        proof=f"sums_cat (m := {m}) (n := {n-m}) {left} {right}"
    v=list(map(sum,zip(*values)))
    out(f"private theorem {prefix} : sums {layer}.weight {start} {n} = {stats(v)} := {proof}")
    return prefix


@cache
def point_weight(f):
    u=[mask(x) for x in f]
    check(0 not in u,"empty tag")
    return len(f),u.count(1),u.count(2)


def prod_weight(entries):
    j=prod(a for a,b,c in entries)
    z=prod(b+c for a,b,c in entries)
    x=prod(b-c for a,b,c in entries)
    return j,(z+x)//2,(z-x)//2


def factor_terms(out,fs,start=0):
    for i,f in enumerate(fs,start):
        body,zone=physical(f)
        out(f"def x{i} : Factor := ⟨{lit(pack(f,15))},{lit(body)},{lit(zone)},{stats(point_weight(f))}⟩")


def factor_map(out,fs):
    out("def fs (i : Nat) : Factor := "+table(["x"+str(i) for i in range(len(fs))]))


def factor_data(out,fs):
    factor_terms(out,fs)
    factor_map(out,fs)


def emit_factors(out,fs):
    factor_data(out,fs)
    holds(out,"tests","fun i => (fs i).ok Seven.pal",len(fs),8)
    out(f"theorem good : ∀ i<{len(fs)}, (fs i).ok Seven.pal = true := from_zero tests")
    out(f"def lib := factors {len(fs)} fs")
    out("def source (i : Nat) := (fs i).words")
    out("theorem trusted : lib.sound Seven.pal.side 1 source := factors_ok good")


def ground():
    out=File("Ground","Seven",["Certificates"])
    e=bits(SEED[1])
    o=bits(SEED[2]+SEED[3])
    out(f"def pal : Palette := ⟨{lit(e)},{lit(o)},{lit(EVEN)},{lit(ODD)}⟩")
    out("theorem palette : pal.ok := by unfold Palette.ok; decide +kernel")
    out.end()
    out=File("Seeds","Seven.Seeds",["Ground"])
    emit_factors(out,SEED)
    out.end()


def emit_col(out,j,col,apart,lib="lib",proof="trusted",source="source",paint="Seven.pal.side",d=1):
    names=sorted(set(col))
    idx={a:i for i,a in enumerate(names)}
    ids=[idx[a] for a in col]
    occ=[0]*len(names)
    for p,t in enumerate(ids):
        occ[t]|=1<<p
    hits=[sum(m for b,m in zip(names,occ) if not apart(a,b)) for a in names]
    pref="c"+str(j)
    for name,v in [("occ",occ),("reach",hits)]:
        out(f"def {pref}{name} (i : Nat) : Nat := "+table([lit(x) for x in v]))
    out(f"def {pref} : Column := ⟨{len(names)}, {packed(names)}, {packed(ids)}, {pref}occ, {pref}reach⟩")
    return pref


def prove_col(out,pref,n,u,lib="lib",proof="trusted",source="source",paint="Seven.pal.side",d=1):
    holds(out,pref+"labels",f"{pref}.labelOK {lib}",u,max(2,4096//u))
    holds(out,pref+"rows",f"{pref}.rowOK",n,1024)
    out(f"theorem {pref}safe : Realizes {paint} {n} {d} ({pref}.layer {lib}) "
        f"(fun i => {source} ({pref}.entry i)) :=\n"
        f"  column_ok {proof} {pref} (from_zero {pref}labels) (from_zero {pref}rows)")


def cat(expr,operator):
    v=expr[0]
    for w in expr[1:]:
        v=f"({operator} {v} {w})"
    return v


def ranges(n,parts):
    return [(n*i//parts,n*(i+1)//parts) for i in range(parts)]


def combine_proofs(pieces,ranges_,operator):
    """Join adjacent interval theorems. Definitional equality checks endpoints."""
    check(len(pieces)==len(ranges_) and len(pieces)>0,'empty proof partition')
    if len(pieces)==1:
        return pieces[0]
    mid=len(pieces)//2
    a=combine_proofs(pieces[:mid],ranges_[:mid],operator)
    b=combine_proofs(pieces[mid:],ranges_[mid:],operator)
    cut=ranges_[mid][0]
    return (f"({operator} (m := {cut-ranges_[0][0]}) "
            f"(n := {ranges_[-1][1]-cut}) {a} {b})")


def intervals(base,scope,title,imports,test,n,chunk,parts):
    # Every module proves its actual offset. The joined conclusion starts at 0.
    paths,proofs=[],[]
    spans=ranges(n,parts)
    for i,(lo,hi) in enumerate(spans):
        name=title+str(i)
        path=base+name
        out=File(path,scope,imports)
        holds(out,'tested',test,hi-lo,chunk,lo)
        proof='part'+name
        out(f"theorem {proof} : holds ({test}) {lo} {hi-lo} := tested")
        out.end()
        paths.append(path)
        proofs.append(proof)
    return paths,combine_proofs(proofs,spans,'holds_cat')


def big_factors(base,scope,fs):
    data=base+'Data'
    if len(fs)>700:
        slices=[]
        for i,(lo,hi) in enumerate(ranges(len(fs),(len(fs)+379)//380)):
            name=base+'Set'+str(i)
            part=File(name,scope,['Ground'])
            factor_terms(part,fs[lo:hi],lo)
            part.end()
            slices.append(name)
        out=File(data,scope,slices)
        factor_map(out,fs)
    else:
        out=File(data,scope,['Ground'])
        factor_data(out,fs)
    out(f"def lib := factors {len(fs)} fs")
    out("def source (i : Nat) := (fs i).words")
    out.end()
    n=len(fs)
    parts=min(12,max(2,(sum(map(len,fs))+22999)//23000))
    paths,pf=intervals(base,scope,'Points',[data],'fun i => (fs i).ok Seven.pal',
                       n,8,min(parts,n))
    out=File(base+'Factors',scope,paths)
    out(f"theorem good : ∀ i<{n}, (fs i).ok Seven.pal = true := from_zero {pf}")
    out("theorem trusted : lib.sound Seven.pal.side 1 source := factors_ok good")
    out.end()
    return data


def big_checks(base,scope,n,refs,cols,axes):
    paths=[]
    cols_module=base+'Columns'
    for j,(ref,col) in enumerate(zip(refs,cols)):
        u=len(set(col))
        chunk=max(2,4096//u)
        parts=min(u,16,max(2 if j==0 else 1,(u*u+149999)//150000))
        module=axes[j] if axes else cols_module
        deps=[module,base+'Factors']
        if parts>1:
            chunks,pf=intervals(base,scope,'Labels'+str(j)+'Part',[module],
                                ref+'.labelOK lib',u,chunk,parts)
            deps.extend(chunks)
        path=base+'Column'+str(j)
        out=File(path,scope,deps)
        if parts==1:
            prove_col(out,ref,n,u)
        else:
            holds(out,'rows',ref+'.rowOK',n,1024)
            out(f"theorem {ref}safe : Realizes Seven.pal.side {n} 1 ({ref}.layer lib) "
                f"(fun i => source ({ref}.entry i)) :=\n"
                f"  column_ok trusted {ref} (from_zero {pf}) (from_zero rows)")
        out.end()
        paths.append(path)
    return paths


def big_totals(base,scope,values):
    n=len(values)
    parts=min(12,max(2,(n+4095)//4096))
    spans=ranges(n,min(n,parts))
    paths,iso,sums=[],[],[]
    for i,(lo,hi) in enumerate(spans):
        part=values[lo:hi]
        path=base+'Range'+str(i)
        out=File(path,scope,[base+'Columns'])
        holds(out,'test','plane.isolated',hi-lo,256,lo)
        prove_sum(out,'plane',part,start=lo,prefix='amount')
        v=stats(map(sum,zip(*part)))
        out(f"theorem iso{i} : holds plane.isolated {lo} {hi-lo} := test")
        out(f"theorem sum{i} : sums plane.weight {lo} {hi-lo} = {v} := amount")
        out.end()
        paths.append(path)
        iso.append('iso'+str(i))
        sums.append('sum'+str(i))
    return paths,combine_proofs(iso,spans,'holds_cat'),combine_proofs(sums,spans,'sums_cat')


def plan_id(columns):
    # Use equality classes in order of first occurrence in each coordinate.
    # The proof itself has no dependence on the hash or on this partition.
    import json
    from hashlib import sha256
    patterns=[]
    for col in columns:
        ids={}
        patterns.append([ids.setdefault(k,len(ids)) for k in col])
    return sha256(json.dumps(patterns,separators=(',',':')).encode()).hexdigest()


def indirect_col(out,j,col,plan):
    """Encode only the assigned separating label pairs. All remaining bits
    are ones. Incorrect or missing separations fail the Lean kernel tests."""
    names=list(dict.fromkeys(col))
    count=len(names)
    inverse={v:i for i,v in enumerate(names)}
    ids=[inverse[v] for v in col]
    occ=[0]*count
    for p,v in enumerate(ids):
        occ[v]|=1<<p
    all_rows=(1<<len(col))-1
    check(len(plan)==count,'omissions length')
    check(all(t==sorted(set(t)) and all(0<=x<count for x in t) for t in plan),
          'omissions label')
    hits=[all_rows^sum(occ[v] for v in row) for row in plan]
    pref='c'+str(j)
    for name,v in [('occ',occ),('reach',hits),('acc',[0,*accumulate(occ)])]:
        out(f'def {pref}{name} (i : Nat) : Nat := '+table([lit(x) for x in v]))
    width=max(1,(count-1).bit_length())
    data=[lit(pack(row,width)) for row in plan]
    out(f'def {pref}data (i : Nat) : Nat := '+table(data))
    out(f'def {pref}len := '+packed([len(row) for row in plan]))
    out(f'def {pref}omit (i : Nat) := (List.range\' 0 ({pref}len i)).map '
        f'(readSlot ({pref}data i) {width} {(1<<width)-1})')
    out(f'def {pref} : Column := ⟨{count}, {packed(names)}, {packed(ids)}, '
        f'{pref}occ, {pref}reach⟩')
    return pref


def thin_checks(base,scope,n,ref,j,axis,plan):
    u=len(plan)
    chunk=max(2,1800//max(1,max(map(len,plan))))
    parts=min(u,8,max(1,(sum(map(len,plan))+18999)//19000))
    path=base+'Column'+str(j)
    test=f'{ref}.thin lib {n} {ref}omit'
    deps=[axis,base+'Factors']
    if parts>1:
        paths,pf=intervals(base,scope,'Cover'+str(j)+'Part',[axis],
                           test,u,chunk,parts)
        deps.extend(paths)
    out=File(path,scope,deps)
    if parts==1:
        pf=holds(out,'labels',test,u,chunk)
    holds(out,'cum',f'{ref}.cumulative {ref}acc',u,128)
    holds(out,'rows',ref+'.rowOK',n,1024)
    out(f'theorem {ref}safe : Realizes Seven.pal.side {n} 1 ({ref}.layer lib) '
        f'(fun i => source ({ref}.entry i)) :=\n'
        f'  thin_ok trusted {ref} (from_zero cum) (from_zero {pf}) (from_zero rows)')
    out.end()
    return path


def tag(key):
    # Distinct names for the roles, even when their dimensions agree.
    head,*tail=key.split(',')
    check(head in tuple(map(str, range(2,10))) and tail in ([],['alt']), 'unexpected side name')
    return ''.join([head,*tail])


def ordered(keys):
    return sorted(keys,key=lambda x:(',' in x, int(x.split(',')[0]), x))


def side_book(key,rows,plans=None):
    k=int(key.split(',')[0])
    base="Book"+tag(key)
    scope="Seven."+base
    reg={}
    codes=[[reg.setdefault(f,len(reg)) for f in row] for row in rows]
    fs=list(reg)
    n=len(rows)
    h=[point_weight(f) for f in fs]
    t=[prod_weight([h[i] for i in row]) for row in codes]
    split=k==7 or len(fs)>700 or (k>=5 and "," in key)
    if split:
        data=big_factors(base,scope,fs)
    else:
        data=base+"Factors"
        out=File(data,scope,["Ground"])
        emit_factors(out,fs)
        out.end()
    raw=[physical(f) for f in fs]
    def apart(i,j):
        return not (raw[i][1] & raw[j][0])
    cols=list(zip(*codes,strict=True))
    hint=plans.get(key) if plans else None
    if hint and (not split or hint['id']!=plan_id(cols)):
        hint=None
    axes=[]
    refs=[]
    if len(fs)>700 or hint:
        for j,col in enumerate(cols):
            name=base+'Axis'+str(j)
            part=File(name,scope,[data]+(['Thin'] if hint else []))
            if hint:
                refs.append(indirect_col(part,j,col,hint['assign'][j]))
            else:
                refs.append(emit_col(part,j,col,apart))
            part.end()
            axes.append(name)
    out=File(base+"Columns",scope,axes or [data])
    if not axes:
        refs=[emit_col(out,j,col,apart) for j,col in enumerate(cols)]
    out("def plane : Layer := "+cat([f"({p}.layer lib)" for p in refs],"Layer.tensor"))
    out("def row (i : Nat) : Book := "+cat([f"(source ({p}.entry i))" for p in refs],"times"))
    out.end()
    if split:
        if hint:
            paths=[thin_checks(base,scope,n,ref,j,axes[j],hint['assign'][j])
                   for j,ref in enumerate(refs)]
        else:
            paths=big_checks(base,scope,n,refs,cols,axes)
        out=File(base+"Checks",scope,paths+([base+"Columns"] if axes else []))
    else:
        out=File(base+"Checks",scope,[base+"Columns"])
        for ref,col in zip(refs,cols):
            prove_col(out,ref,n,len(set(col)))
    out(f"theorem checkRows : Realizes Seven.pal.side {n} {k} plane row := " +
        cat([p+"safe" for p in refs],"tensor_ok"))
    out.end()
    if split:
        paths,isolated,total=big_totals(base,scope,t)
        out=File(base+"Totals",scope,paths)
    else:
        out=File(base+"Totals",scope,[base+"Columns"])
        holds(out,"iso","plane.isolated",n,256)
        prove_sum(out,"plane",t,limit=128,prefix="total")
        isolated,total="iso","total"
    out(f"theorem valid (dummy : Realizes Seven.pal.side {n} {k} plane row) : "
        f"SplitProof Seven.pal {k} (many {n} row) {sum(v[0] for v in t)} {sum(v[2] for v in t)} :=\n"
        f"  of_layer dummy (from_zero {isolated}) {total}")
    out.end()
    out=File(base,scope,[base+"Checks",base+"Totals"])
    out(f"def words := many {n} row")
    out(f"theorem result : SplitProof pal {k} words "
        f"{sum(v[0] for v in t)} {sum(v[2] for v in t)} := valid checkRows")
    out.end()
    print(base,n,len(fs),[sum(v[i] for v in t) for i in range(3)],flush=True)


def directional(key,n,m):
    """Check all pairs across two physical books in the indicated order."""
    k=int(key)
    a,b="Book"+key,"Book"+key+"alt"
    out=File("Direction"+key,"Seven.D"+key,["Direction",a,b])
    out("theorem solid : PureSeed pal := by unfold PureSeed; decide +kernel")
    tests=[]
    proofs=[]
    for j in range(k):
        ref,jref=f"{a}.c{j}",f"{b}.c{j}"
        left,right=f"{a}.fs ({ref}.entry i)",f"{b}.fs ({jref}.entry j)"
        for name,count,index,ref0,base in (("l",n,"i",ref,a),("r",m,"j",jref,b)):
            # Numerical bounds are the ones used to index the checked lists.
            test=f"fun x => decide ({ref0}.entry x < {base}.lib.count)"
            holds(out,name+str(j),test,count,max(1,count))
        tests.append(f"(link pal ({left}) ({right}))")
        proofs.append(f"(linked_factors palette solid ({a}.good _ (of_decide_eq_true "
                      f"(from_zero l{j} i hi))) ({b}.good _ (of_decide_eq_true "
                      f"(from_zero r{j} j hj))))")
    out("def test (i j : Nat) : Link := "+cat(tests,"Link.combine"))
    out(f"theorem sound : ∀ i<{n}, ∀ j<{m}, Linked pal.side {k} "
        f"({a}.row i) ({b}.row j) (test i j) :=\n"
        f"  fun i hi j hj => "+cat(proofs,"linked_product"))
    holds(out,"ok",f"fun i => (List.range' 0 {m}).all (fun j => (test i j).test)",n,
          max(1,512//m))
    out(f"theorem result : Cross (out pal.side {a}.words) (inn pal.side {b}.words) :=\n"
        f"  direction sound (from_zero ok)")
    out.end()


def split_ten():
    fibres,groups=defaultdict(list),defaultdict(list)
    for x,y in sorted(ten_words()):
        fibres[x].append(y)
    for x,ys in fibres.items():
        groups[tuple(ys)].append(x)
    return [(tuple(xs),ys) for ys,xs in groups.items()]


def main():
    global DEST
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('directory',type=Path)
    p.add_argument('widths',type=int,nargs='*',choices=range(2,10))
    p.add_argument('--data',type=Path,default=DATA/'code.json.gz')
    p.add_argument('--plans',type=Path,default=Path(__file__).with_name('omissions.json.gz'))
    p.add_argument('--placement',action='store_true')
    p.add_argument('--seed-only',action='store_true')
    args=p.parse_args()
    DEST=args.directory
    DEST.mkdir(exist_ok=True,parents=True)
    if args.seed_only:
        ground()
        return
    plans=read(args.plans) if args.plans.is_file() else {}
    extra=Path(__file__).with_name('extra-omissions.json.gz')
    if extra.is_file():
        plans.update(read(extra))
    cert=read(args.data)
    if args.placement:
        from preceding import replay
        cert=replay(cert,read(DATA/'verified.json')['side_counts'],'placement')
    fs=[factor(map(turn,f)) for f in cert["factors"]]
    ground()
    for key in ordered(['2',*cert['books']]):
        if args.widths and int(key.split(',')[0]) not in args.widths:
            continue
        rows=split_ten() if key=='2' else [tuple(fs[i] for i in row) for row in cert["books"][key]]
        side_book(key,rows,plans)
    for a,b in cert.get("links",[]):
        check(b==a+",alt" and a in tuple("3456789"), "unsupported link")
        if not args.widths or int(a) in args.widths:
            if int(a)<5:
                directional(a,len(cert["books"][a]),len(cert["books"][b]))
            else:
                from extend import generate
                def get_rows(key):
                    return [tuple(fs[i] for i in r) for r in cert["books"][key]]
                generate(sys.modules[__name__],a,get_rows(a),get_rows(b))


if __name__=="__main__":
    main()
