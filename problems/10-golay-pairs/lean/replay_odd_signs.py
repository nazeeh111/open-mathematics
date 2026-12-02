"""Generate kernel sign exclusions for a normalized odd-half-length selector table."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from generate_sign_parity import parity_certificate

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from golay_support import product, star
from search4p import encode, recover, verify


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length()-1
        m ^= low


def affine_edges(n, s, t):
    """Retain parity-row traces giving each edge sign as an affine character."""
    constant = 1 << n
    u,v=s&~t,s&t
    lags = []
    for k in range(1,n):
        a,b=u&(u>>k),v&(v>>k)
        edges=[(i,i+k) for i in bits(a)] + [(i,i+k) for i in bits(b)]
        if not edges:
            continue
        assert len(edges)%2 == 0
        key=a^b^((a^b)<<k)^(constant*(len(edges)//2%2))
        lags.append((k,key,edges))
    lags.sort(key=lambda row:(len(row[2]),-row[0]))
    # Eliminate sign variables with the constant in the low pivot position.
    basis={}
    for k,key,_ in lags:
        value=((key%constant)<<1)|(key//constant)
        trace=1<<k
        while value>1:
            j=value.bit_length()-1
            if j not in basis:
                basis[j]=value,trace
                break
            row,old=basis[j]
            value^=row
            trace^=old
        assert value != 1

    def normalize(i):
        value=2<<i
        trace=0
        for j in sorted(basis,reverse=True):
            if value>>j&1:
                row,old=basis[j]
                value^=row
                trace^=old
        return (value>>1)|((value&1)*constant),trace

    var={i:normalize(i) for i in bits(s)}
    projected={}
    source={k:key for k,key,_ in lags}
    for k,_,es in lags:
        projected[k]=[(i,j,var[i][0]^var[j][0],var[i][1]^var[j][1]) for i,j in es]
    return var,source,projected


def restrict_sources(claims,source):
    used=sorted({k for _,_,_,trace in claims for k in bits(trace)})
    positions={k:j for j,k in enumerate(used)}
    return ([(k,source[k]) for k in used],
            [(i,j,f,sum(1<<positions[k] for k in bits(trace))) for i,j,f,trace in claims])


def character_certificate(n, data):
    """Test all degree-two consequences of the signed lag sums modulo eight."""
    constant=1<<n
    var,source,projections=data
    free=sorted({j for m,_ in var.values() for j in bits(m%constant)})
    column={j:1+i for i,j in enumerate(free)}
    pairs={(i,j):q for q,(i,j) in enumerate(
        ((i,j) for i in free for j in free if j<i),start=len(free)+1)}
    rows={}
    for k,cs in projections.items():
        weights=Counter()
        for _,_,f,_ in cs:
            weights[f%constant]+=(-1 if f&constant else 1)
        total=sum(weights.values())
        assert total%4==0
        rel=(total//4)%2
        for i in free:
            wi=sum(w for m,w in weights.items() if (m>>i)&1)
            assert wi%2==0
            rel |= (wi//2%2) << column[i]
            for j in free:
                if j>=i: break
                w2=sum(w for m,w in weights.items() if m>>i&m>>j&1)
                rel |= (w2%2) << pairs[i,j]
        history=1<<k
        while rel>1:
            pivot=rel.bit_length()-1
            if pivot not in rows:
                rows[pivot]=(rel,history)
                break
            ro,h=rows[pivot]
            rel^=ro
            history^=h
        if rel==1:
            ks=list(bits(history))
            claims=[c for k in ks for c in projections[k]]
            rs,normalized=restrict_sources(claims,source)
            return ks,rs,normalized
    return None


def exact_tree(n,s,t,data):
    """A complete binary split; discard a branch only after a forced lag imbalance."""
    constant=1<<n
    var,source,projections=data
    terms={k:[f for _,_,f,_ in cs] for k,cs in projections.items()}
    used=set()
    witness=None

    def visit(fixed,value):
        nonlocal witness
        votes=Counter()
        for k,forms in terms.items():
            balance=0
            radius=0
            remaining=[]
            for form in forms:
                mask=form%constant
                loose=mask&~fixed
                if loose:
                    radius+=1
                    remaining.append(loose)
                else:
                    bit=((mask&value).bit_count()+(form//constant))%2
                    balance+=1-2*bit
            if abs(balance)>radius:
                used.add(k)
                return k
            if radius:
                # Prioritize variables that can settle short residual lags.
                weight=max(1,128//(1+radius-abs(balance)))
                for loose in remaining:
                    for j in bits(loose):
                        votes[j]+=weight
        if not votes:
            negative=sum(((((form%constant)&value).bit_count()+form//constant)%2)<<j for j,(form,_) in var.items())
            sparse=[[1-2*((negative>>i)&1) if mask>>i&1 else 0 for i in range(n)] for mask in (s&~t,s&t)]
            binary=recover(sparse)
            verify(binary)
            x,y=encode(binary)
            if (constant-1)^x^y!=s or (constant-1)^x^star(y,n)!=t:
                raise ValueError("reconstructed binary witness masks disagree")
            witness=(x,y)
            return None
        j=max(votes,key=lambda k:(votes[k],-k))
        bit=1<<j
        left=visit(fixed|bit,value)
        if witness is not None:return None
        right=visit(fixed|bit,value|bit)
        if witness is not None:return None
        return j,left,right

    tree=visit(0,0)
    if witness is not None: return {"witness":witness}
    ks=sorted(used)
    cache,normalized=restrict_sources([c for k in ks for c in projections[k]],source)
    edges={}
    offset=0
    for k in ks:
        size=len(projections[k])
        edges[k]=normalized[offset:offset+size]
        offset+=size
    return {"rows":cache,"cases":edges,"tree":tree}


def tree_source(result,n,s,t):
    cache=result["rows"]
    cases=result["cases"]
    lines=["open GenericWalsh ExactCharacterTree",
           "def sources : List Source := ["+",".join(f"({k},0x{m:x})" for k,m in cache)+"]"]
    for k,edges in cases.items():
        lines+= [f"def edges{k} : List Claim := [",",\n".join(f"  (({i},{j}),0x{m:x},0x{q:x})" for i,j,m,q in edges)+"]"]
    lines.append("def lags : List RowCase := ["+",".join(f"({k},edges{k})" for k in cases)+"]")
    index={k:i for i,k in enumerate(cases)}
    memo={}
    def emit(tree):
        if tree not in memo:
            if isinstance(tree,int):
                expr=f".leaf {index[tree]}"
            else:
                j,left,right=tree
                l,r=emit(left),emit(right)
                expr=f".branch {j} {l} {r}"
            name=f"tree{len(memo)}"
            memo[tree]=name
            lines.append(f"def {name} : Tree := {expr}")
        return memo[tree]
    root=emit(result["tree"])
    lines += [f"private theorem checked : ExactCharacterTree.check {n} 0x{s:x} 0x{t:x} sources lags {root} = true := by decide +kernel",
              f"private theorem one : MajoritySigns.Excluded {n} 0x{s:x} 0x{t:x} :=",
              f"  ExactCharacterTree.excludes {n} (by decide) _ _ _ _ _ checked"]
    return lines


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_table(path, n, require_complete, receipt_path=None):
    """The numerical domain indicator comes from the search coordinator's receipt."""
    raw = path.read_bytes()
    table_hash = digest(raw)
    if raw and not raw.endswith(b"\n"):
        raise ValueError("expected a terminal newline in the signed-case archive")
    record_path = receipt_path or path.parent / "result.json"
    enumeration = {}
    if receipt_path is not None or (path.name=="selectors.tsv" and record_path.exists()):
        enumeration = json.loads(record_path.read_text())
        if enumeration["selectors_sha256"] != table_hash:
            raise ValueError("table hash disagrees with its search receipt")
    if require_complete and not enumeration.get("complete_universe",False):
        raise ValueError("no complete-universe search receipt for this table")
    limit = (1 << n) - 1
    p = n//2
    ordered = {}
    for line in raw.decode("ascii").splitlines():
        seed_text, first, second, status = line.split("\t")
        seed, s, t = int(seed_text), int(first,16), int(second,16)
        if (s,t) in ordered:
            raise ValueError(f"duplicate ordered masks {s:x}, {t:x}")
        if not all(0<m<=limit and m&1 and m^star(m,n)==limit for m in (s,t)):
            raise ValueError(f"invalid normalized mirror selectors at seed {seed}")
        fold = (s>>p) ^ (s&((1<<p)-1))
        if seed != fold % (1<<(p//2)):
            raise ValueError(f"incorrect fold seed {seed}")
        if product(s,t) ^ product(limit,s&t) != 1 << (n-1):
            raise ValueError(f"ordinary selector equation fails at seed {seed}")
        ordered[s,t] = status
    if enumeration:
        if dict(Counter(ordered.values())) != enumeration["sign_counts"]:
            raise ValueError("table status totals disagree with the enumeration receipt")
        counts=enumeration["counts"]
        reported_count=counts["ordered_masks"] if "ordered_masks" in counts else counts["hits"]+counts["expanded"]
        if reported_count!=len(ordered):
            raise ValueError("ordered row count disagrees with the enumeration receipt")
        if n==146 and enumeration["complete_universe"]:
            expected_orbits=(511**4+1)//2
            if "interval" in enumeration and enumeration["interval"]!=[0,expected_orbits]:
                raise ValueError("length-146 receipt claims the wrong complete CRT interval")
            coverage=counts.get("orbits",counts.get("range"))
            if coverage!=expected_orbits:
                raise ValueError("length-146 receipt lacks the full CRT orbit count")
    if require_complete and any((t,s) not in ordered for s,t in ordered):
        raise ValueError("complete table lacks a swapped orientation")
    return ordered, table_hash, enumeration


def family_bounds(n):
    bounds=[]
    for base in (2,10,26):
        bound=0
        power=1
        while power<=n:
            bound+=1
            power*=base
        bounds.append(bound)
    return bounds


def outside(n):
    a,b,c=family_bounds(n)
    return all(2**i*10**j*26**k!=n for i in range(a) for j in range(b) for k in range(c))


def generate(n, a, b, force_exact=False):
    ident = digest(f"{n}:{a:x}:{b:x}".encode())[:24]
    name = "Masks_" + ident
    header = [
        "import ExactCharacterTree",
        "import BinaryWitness",
        "namespace " + name,
        "set_option Elab.async false",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 50000",
        ""
    ]
    affine = []
    for s,t in ((a,b),(b,a)):
        ks = parity_certificate(s,t,n)
        if ks is not None:
            affine.append((len(ks),s,t,ks))
    if affine:
        _,s,t,ks = min(affine)
        kind = "parity"
        body = [f"def lags : List Nat := {ks}",
                f"private theorem checked : GenericPacked.check {n} 0x{s:x} 0x{t:x} lags = true := by decide +kernel",
                f"private theorem one : MajoritySigns.Excluded {n} 0x{s:x} 0x{t:x} :=",
                f"  GenericPacked.excludes {n} (by decide) _ _ _ checked"]
    else:
        forms = []
        prepared={(s,t):affine_edges(n,s,t) for s,t in ((a,b),(b,a))}
        for (s,t),data in prepared.items():
            candidate = None if force_exact else character_certificate(n,data)
            if candidate:
                ks,rs,cs = candidate
                cost=len(cs)*(1+len(rs))+len(rs)*n
                forms.append((cost,s,t,ks,rs,cs))
        if not forms:
            # Select the orientation with fewer actually occurring residual coordinates.
            def freedom(key):
                union=0
                for cs in prepared[key][2].values():
                    for _,_,form,_ in cs:union |= form % (1<<n)
                return union.bit_count(),key
            s,t=min(prepared,key=freedom)
            result=exact_tree(n,s,t,prepared[s,t])
            if "witness" in result:
                x,y=result["witness"]
                header += [f"def xMask : Nat := 0x{x:x}",f"def yMask : Nat := 0x{y:x}",
                           f"theorem all_lags : BinaryWitness.allLags {n} xMask yMask=true := by decide +kernel",
                           f"theorem actual_pair : Golay.binary {n} (Golay.rowA xMask) ∧ Golay.binary {n} (Golay.rowA yMask) ∧ Golay.complementary {n} (Golay.rowA xMask) (Golay.rowA yMask) := BinaryWitness.confirmed {n} xMask yMask all_lags"]
                if outside(n):
                    if n==146:
                        header += ["theorem unrestricted : Golay.OutsideWitness := BinaryWitness.at146 xMask yMask all_lags"]
                    else:
                        a_bound,b_bound,c_bound=family_bounds(n)
                        header += [f"private theorem outside_length : ¬Golay.family {n} := by",
                                   f"  apply BinaryWitness.outside_family {n} {a_bound} {b_bound} {c_bound} <;> decide +kernel",
                                   f"theorem unrestricted : Golay.OutsideWitness := ⟨{n},by decide,outside_length,Golay.rowA xMask,Golay.rowA yMask,actual_pair⟩"]
                header += ["#print axioms actual_pair"]
                if outside(n): header.append("#print axioms unrestricted")
                header += [f"end {name}",""]
                return "witness",name,"\n".join(header).encode()
            kind="exact"
            body=tree_source(result,n,s,t)
        else:
            _,s,t,ks,rows,edges = min(forms)
            kind = "mod8"
            body = ["open GenericWalsh", f"def lags : List Nat := {ks}",
                    "def sources : List Source := ["+",".join(f"({k},0x{m:x})" for k,m in rows)+"]",
                    "def claims : List Claim := [",
                    ",\n".join(f"  (({i},{j}),0x{m:x},0x{q:x})" for i,j,m,q in edges)+"]",
                    f"private theorem checked : check {n} 0x{s:x} 0x{t:x} lags sources claims = true := by decide +kernel",
                    f"private theorem one : MajoritySigns.Excluded {n} 0x{s:x} 0x{t:x} :=",
                    f"  excludes {n} (by decide) _ _ _ _ _ checked"]
    body.extend([f"theorem both : MajoritySigns.Excluded {n} 0x{a:x} 0x{b:x} ∧",
                 f"    MajoritySigns.Excluded {n} 0x{b:x} 0x{a:x} :=",
                 ("  ⟨one,MajoritySigns.swap _ _ _ one⟩" if s==a else "  ⟨MajoritySigns.swap _ _ _ one,one⟩"),
                 "#print axioms both", f"end {name}", ""])
    return kind, name, "\n".join(header+body).encode()


def replay(n, ordered, work, lean, jobs, reuse, force_exact):
    expected = {tuple(sorted(pair)) for pair in ordered}
    proof_env = dict(os.environ, LEAN_PATH=str(HERE))
    version = subprocess.check_output(lean+["--version"],cwd=HERE,text=True).strip()
    # Source hashes disclose the exact replay code; compiled hashes also guard resumed proofs.
    dependencies = {}
    for stem in ["GenericPacked","GenericWalsh","ExactCharacterTree","BinaryWitness","OddSignArchive","Walsh136","QuadraticSigns","SignParity",
                 "MajoritySigns","Golay","FromGolay","SelectorIdentity","Mirror"]:
        dependencies[stem] = {ext:digest((HERE/f"{stem}.{ext}").read_bytes()) for ext in ("lean","olean")}
    toolchain = {"lean":version,"dependencies":dependencies}
    tool_hash = digest(json.dumps(toolchain,sort_keys=True).encode())
    work.mkdir(exist_ok=True,parents=True)
    def one(pair):
        a,b=pair
        result=generate(n,a,b,force_exact)
        if result is None:
            return {"a":hex(a),"b":hex(b),"status":"unproved"}
        kind,name,data=result
        src,log,pin,obj=(work/f"{name}.{ext}" for ext in ("lean","log","json","olean"))
        req={"a":hex(a),"b":hex(b),"status":kind,"source":src.name,"sha256":digest(data),"toolchain":tool_hash}
        if reuse and pin.exists() and src.exists() and log.exists() and obj.exists():
            stored=json.loads(pin.read_text())
            if all(stored.get(k)==v for k,v in req.items()) and digest(src.read_bytes())==req["sha256"] and digest(log.read_bytes())==stored.get("log_sha256") and digest(obj.read_bytes())==stored.get("olean_sha256"):
                return stored
        src.write_bytes(data)
        with log.open("w") as stream:
            subprocess.run(lean+[f"--root={work}","-j1","-s","65536","-DwarningAsError=true","-o",str(obj),str(src)],cwd=HERE,
                           env=proof_env,check=True,stdout=stream,stderr=subprocess.STDOUT)
        axioms=log.read_text().strip()
        if kind=="witness":
            expected_names=[name+".actual_pair"]+([name+".unrestricted"] if outside(n) else [])
            actual_names=[]
            for line in axioms.splitlines():
                report=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]",line)
                if report is None or not set(report[2].split(", ")).issubset({"propext","Classical.choice","Quot.sound"}):
                    raise ValueError(f"unexpected positive witness axiom report in {log}")
                actual_names.append(report[1])
            if actual_names!=expected_names: raise ValueError("missing positive theorem axiom report")
            values=re.findall(r"def [xy]Mask : Nat := (0x[0-9a-f]+)",src.read_text())
            if len(values)!=2: raise ValueError("witness source lacks its two rows")
            x,y=(int(v,16) for v in values)
            verify([[1-2*((z>>i)&1) for i in range(n)] for z in (x,y)])
            lo=(1<<n)-1
            if tuple(sorted((lo^x^y,lo^x^star(y,n))))!=(a,b):
                raise ValueError("final witness does not match the input masks")
            return {**req,"witness_rows":values,"outside_family_verified":outside(n),"kernel_axioms":axioms,"olean_sha256":digest(obj.read_bytes()),"log_sha256":digest(log.read_bytes())}
        if axioms!=f"'{name}.both' depends on axioms: [propext, Classical.choice, Quot.sound]":
            raise ValueError(f"unexpected axiom report in {log}")
        # Read the completed theorem statement back from the file actually passed to Lean.
        declaration = re.search(r"theorem both : MajoritySigns.Excluded (\d+) (0x[0-9a-f]+) (0x[0-9a-f]+) ∧\s+"
                                r"MajoritySigns.Excluded (\d+) (0x[0-9a-f]+) (0x[0-9a-f]+) :=",src.read_text())
        if declaration is None or tuple(int(x,0) for x in declaration.groups())!=(n,a,b,n,b,a):
            raise ValueError(f"kernel theorem mask mismatch in {src}")
        record={**req,"log_sha256":digest(log.read_bytes()),"olean_sha256":digest(obj.read_bytes()),"kernel_axioms":axioms}
        tmp=pin.with_suffix(".tmp")
        tmp.write_text(json.dumps(record,sort_keys=True)+"\n")
        tmp.replace(pin)
        return record
    with ThreadPoolExecutor(max_workers=jobs) as executor:
        reports=list(executor.map(one,sorted(expected)))
    actual={(int(r["a"],16),int(r["b"],16)) for r in reports}
    if actual!=expected or len(reports)!=len(actual):
        raise ValueError("generated theorem manifest differs from canonical mask set")
    return toolchain,reports


def bind_archive(n,table_bytes,ordered,reports,work,lean):
    (work/"archive-input.tsv").write_bytes(table_bytes)
    if any(r["status"] in ("witness","unproved") for r in reports):
        return None
    modules={(int(r["a"],16),int(r["b"],16)):Path(r["source"]).stem for r in reports}
    text=["import OddSignArchive"]
    text.extend("import "+module for module in modules.values())
    text.extend(["",f"namespace SignedArchive{n}", "set_option maxRecDepth 100000",
                 "set_option maxHeartbeats 0",
                 'def text : String := include_str "archive-input.tsv"',
                 f"def checked : List (OddSignArchive.Checked {n}) := ["])
    entries=[]
    for s,t in ordered:
        module=modules[tuple(sorted((s,t)))]
        direction=1 if s<=t else 2
        entries.append(f"  ⟨0x{s:x},0x{t:x},{module}.both.{direction}⟩")
    text.extend([",\n".join(entries),"]",
                 "private theorem exact_parse : OddSignArchive.parse text = some (checked.map OddSignArchive.pair) := by decide +kernel",
                 "theorem excludes_every_archived_row (rows : List (Nat × Nat))",
                 "    (hs : OddSignArchive.parse text=some rows) (s t : Nat) (hm : (s,t)∈rows) :",
                 f"    MajoritySigns.Excluded {n} s t :=",
                 f"  OddSignArchive.excludes_every_row {n} text checked exact_parse rows hs s t hm",
                 "#print axioms excludes_every_archived_row",f"end SignedArchive{n}",""])
    src=work/"ArchiveChecked.lean"
    src.write_text("\n".join(text))
    obj=src.with_suffix(".olean")
    log=src.with_suffix(".log")
    with log.open("w") as stream:
        subprocess.run(lean+[f"--root={work}","-j1","-s","65536","-DwarningAsError=true","-o",str(obj),str(src)],
                       check=True,cwd=HERE,env=dict(os.environ,LEAN_PATH=os.pathsep.join((str(work),str(HERE)))),
                       stdout=stream,stderr=subprocess.STDOUT)
    theorem=f"SignedArchive{n}.excludes_every_archived_row"
    axioms=log.read_text().strip()
    if axioms!=f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" and not (
            not reports and axioms.startswith(f"'{theorem}' ") and "sorryAx" not in axioms):
        raise ValueError(f"unexpected aggregate axiom report in {log}")
    return {"theorem":theorem,"source_sha256":digest(src.read_bytes()),"olean_sha256":digest(obj.read_bytes()),
            "kernel_axioms":axioms,"input_sha256":digest(table_bytes)}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("length",type=int)
    cli.add_argument("table",type=Path)
    cli.add_argument("output",type=Path)
    cli.add_argument("--jobs",type=int,default=2)
    cli.add_argument("--receipt",type=Path,help="matching coordinator result.json for a copied or renamed table")
    cli.add_argument("--force-exact",action="store_true",help="exercise the exact decision tree in place of modulo-eight tests")
    cli.add_argument("--reuse",action="store_true",help="reuse successful logs with identical source and compiled dependencies")
    cli.add_argument("--require-complete",action="store_true",help="require a complete-universe search receipt for the numerical input")
    cli.add_argument("--lean",nargs="+",default=["lean"])
    args=cli.parse_args()
    if args.length < 6 or args.length%4!=2 or args.jobs<1:cli.error("expected n=2p with odd p≥3 and jobs≥1")
    if not __debug__:cli.error("replay requires Python assertions enabled")
    runner_sha=digest(Path(__file__).read_bytes())
    ordered,table_hash,scope=read_table(args.table,args.length,args.require_complete,args.receipt)
    table_bytes=args.table.read_bytes()
    if digest(table_bytes)!=table_hash: raise ValueError("input table changed while being read")
    args.output.mkdir(parents=True,exist_ok=True)
    lock=(args.output/"replay.lock").open("a")
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    previous=args.output/"verified.json"
    if previous.exists():
        previous.replace(args.output/("verified-"+digest(previous.read_bytes())+".json"))
    toolchain,reports=replay(args.length,ordered,args.output.resolve(),args.lean,args.jobs,args.reuse,args.force_exact)
    counts=Counter(r["status"] for r in reports)
    aggregate=bind_archive(args.length,table_bytes,ordered,reports,args.output.resolve(),args.lean)
    if runner_sha!=digest(Path(__file__).read_bytes()): raise ValueError("driver source changed during replay")
    receipt={"length":args.length,"ordered_rows":len(ordered),"canonical_pairs":len(reports),
             "all_pairs_excluded":counts["unproved"]==counts["witness"]==0,"both_orders":counts["unproved"]==counts["witness"]==0,"table_sha256":table_hash,
             "script_sha256":runner_sha,"status_counts":dict(counts),
             "enumeration_interval":scope.get("interval"),"enumeration_complete":scope.get("complete_universe"),
             "enumeration_orbits":scope.get("counts",{}).get("orbits",scope.get("counts",{}).get("range")),
             "aggregate_theorem":aggregate,"environment":toolchain,"proofs":reports}
    pending=args.output/"verified.tmp"
    pending.write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    pending.replace(args.output/"verified.json")
    print(json.dumps({k:v for k,v in receipt.items() if k not in ("environment","proofs")},sort_keys=True))
    sys.exit(1 if counts["unproved"] else 0)
