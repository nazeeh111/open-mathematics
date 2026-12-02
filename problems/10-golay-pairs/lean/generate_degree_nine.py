"""Build and check 32 degree-nine filter/field-root DFA certificates for Lean.

The filter list comes from the external all-prime classification. The checker
regenerates the four accepted blocks and the graph independently from the
coefficient recurrence at each root. Lean independently checks the supplied transition witnesses and their Gram matrices.
"""
import hashlib
import itertools
import json
from pathlib import Path

from generate_filter_language import digit, signs

HERE = Path(__file__).resolve().parent
DEGREE = 9
WIDTH = 20
FIELD = 5
ROOTS = (2,3)


def blocks_and_table(w, root):
    modulus=5**DEGREE
    def legal(history, head):
        total=0
        for j in range(DEGREE+1):
            a,b=signs(head)
            total+=w[DEGREE-j]*a-root*w[j]*b
            history,head=divmod(history,5)
        return total%FIELD==0
    def advance(history,head):
        return (5*history+head)%modulus
    graph={}
    pending=[0]
    seen={0}
    accepting=set()
    for history in pending:
        edges={d:advance(history,d) for d in range(1,5) if legal(history,d)}
        graph[history]=edges
        for target in edges.values():
            if target not in seen:
                seen.add(target);pending.append(target)
        h=history
        for _ in range(DEGREE):
            if not legal(h,0):break
            h=advance(h,0)
        else:
            accepting.add(history)
    good=set(accepting)
    while True:
        updated=good|{h for h,edges in graph.items() if any(target in good for target in edges.values())}
        if updated==good:break
        good=updated
    paths=[(0,())]
    for _ in range(WIDTH):
        paths=[(target,prefix+(d,)) for h,prefix in paths for d,target in graph[h].items() if target in good]
    blocks=sorted(p for h,p in paths if h in accepting)
    if len(blocks)!=4:raise ValueError("expected four shortest accepted blocks")
    first=list(map(signs,blocks[0]))
    neg=tuple(digit(-a,-b) for a,b in first)
    second=list(map(signs,next(b for b in blocks if b!=blocks[0] and b!=neg)))
    u=[[(a[j]+b[j])//2 for j in (0,1)] for a,b in zip(first,second)]
    v=[[(a[j]-b[j])//2 for j in (0,1)] for a,b in zip(first,second)]
    if not all(bool(a)==bool(b) for a,b in u):
        raise ValueError("first signed column uses different supports in the two rows")
    got={tuple(digit(e*a[0]+f*b[0],e*a[1]+f*b[1]) for a,b in zip(u,v))
         for e,f in itertools.product((-1,1),repeat=2)}
    if got!=set(blocks):raise ValueError("signed block reconstruction failed")
    masks=[sum(1<<j for j in range(WIDTH) if u[j][0]),
           *(sum(1<<j for j in range(WIDTH) if u[j][c]+v[j][c]<0) for c in (0,1))]
    prefixes={b[:j] for b in blocks for j in range(WIDTH)}
    starts=[(0,())]
    index={starts[0]:0}
    cells=[]
    for h,p in starts:
        if (h in accepting)!=(p==()):
            raise ValueError("coefficient and block-trie states disagree at end padding")
        edges=[]
        for d in range(1,5):
            if d not in graph[h]:
                edges.append(0);continue
            ext=None if p is None else p+(d,)
            pref=() if ext in blocks else ext if ext in prefixes else None
            q=graph[h][d],pref
            if q not in index:
                index[q]=len(starts);starts.append(q)
            edges.append(index[q])
        packed=0
        for d in p or ():
            packed=5*packed+d
        cells.append((h,0 if p is None else packed+1,edges))
    return blocks,masks,cells,len(graph)


def read_filters():
    lang=json.loads((HERE.parent/"degree9-language-results.json").read_text())["filters"]
    records=json.loads((HERE.parent/"degree9-filters.results.json").read_text())["result"]["primitive_admitted"]
    if len(lang)!=16 or [(v["prime"],v["filter"],v["shortest"]) for v in lang] != [tuple(x) for x in records]:
        raise ValueError("degree-nine source tables disagree")
    if len(set(tuple(v["filter"]) for v in lang))!=16 or any(
            v["prime"]!=FIELD or v["shortest"]!=WIDTH or len(v["filter"])!=DEGREE+1 for v in lang):
        raise ValueError("unexpected filter scope")
    return lang


def emit_part(part,entries):
    lines=['import BlockFilterNorm','',f'namespace DegreeNinePart{part}',
           'open QuarticBlock FilterLanguage BlockFilterCore','',
           'set_option Elab.async false','set_option maxRecDepth 20000',
           'set_option maxHeartbeats 0','']
    def cell(h,p,ptr):
        if part==0:
            return f'  node 9 20 {h} {p} {ptr}'
        # State contents are input data, so materialize digits rather than
        # making the kernel re-extract them at each coefficient lookup.
        def unpack(x):
            ds=[]
            while x:
                x,d=divmod(x,5)
                ds.append(d)
            return ds
        prefix='none' if p==0 else f'some {unpack(p-1)}'
        return f'  ⟨{unpack(h)},{prefix},{ptr}⟩'
    names=[]
    for idx,(w,root,masks,cells) in enumerate(entries):
        code=f"code{idx}"
        names.append(code)
        support,first,second=masks
        lines.extend([f'private def {code} : Code := ⟨{root},{w},{support:#x},{first:#x},{second:#x}⟩',
                      f'private def cells{idx} : List Node := [',
                      ',\n'.join(cell(h,p,edges) for h,p,edges in cells),']',
                      f'private theorem transitions{idx} : checked ⟨20,9,5,{code}⟩ cells{idx}=true := by decide +kernel',
                      f'private theorem gram{idx} : gramCheck 20 {code}=true := by decide +kernel',''])
    lines.extend(['def codes : List Code := ['+','.join(names)+']',
                  'theorem evidence (c : Code) (hc : c∈codes) :',
                  '    (∃ rows, checked ⟨20,9,5,c⟩ rows=true) ∧ gramCheck 20 c=true := by',
                  '  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at hc',
                  '  rcases hc with '+' | '.join(['rfl']*len(entries))])
    lines.extend(f'  · exact ⟨⟨cells{i},transitions{i}⟩,gram{i}⟩' for i in range(len(entries)))
    lines.extend(['',f'end DegreeNinePart{part}',''])
    return '\n'.join(lines)


def generate():
    inputs=read_filters()
    entries=[]
    dimensions=[]
    for v in inputs:
        w=v["filter"]
        prior={tuple(digit(1 if a=="+" else -1,1 if b=="+" else -1) for a,b in zip(x,y))
               for x,y in v["blocks"]}
        for root in ROOTS:
            blocks,masks,cells,size=blocks_and_table(w,root)
            expected=prior if root==2 else {tuple(digit(signs(d)[0],-signs(d)[1]) for d in b) for b in prior}
            if set(blocks)!=expected or size!=v["word_graph_states"] or len(cells)+1!=v["trie_product_states"]:
                raise ValueError(f"external controls differ for filter {w}, root {root}: {size,len(cells)}")
            entries.append((w,root,masks,cells))
            dimensions.append(len(cells))
    out=HERE/'DegreeNine'
    out.mkdir(exist_ok=True)
    # The first mixed-root shard cross-checks two root pairs. The remaining
    # direct tables use root two and one representative per reciprocal pair.
    groups=[entries[:4]]+[[e] for e in entries[4:16] if e[1]==2]
    for part,group in enumerate(groups):
        (out/f"Part{part}.lean").write_text(emit_part(part,group))
    literal='[\n  '+',\n  '.join(str(v["filter"]) for v in inputs)+']'
    (out/'Filters.lean').write_text('import Std\n\nnamespace DegreeNineLanguage\n'
        'def filters : List (List Nat) := '+literal+'\nend DegreeNineLanguage\n')
    print(json.dumps({"cases":len(entries),"direct_lean_certificates":sum(map(len,groups)),"state_counts":dimensions,
          "projection_sha256":hashlib.sha256(json.dumps([(w,r,masks) for w,r,masks,_ in entries],separators=(',',':')).encode()).hexdigest()}))


if __name__=='__main__':
    generate()
