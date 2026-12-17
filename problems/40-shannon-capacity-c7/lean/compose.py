#!/usr/bin/env python3
"""Emit a straight-line separation proof for the 700-letter construction.

The terminal trie groups identical suffix languages. The resulting theorem
is parametric in the supplied side codes. No imported theorem about an external
certificate is assumed.
"""
from collections import defaultdict
from functools import cache
from itertools import combinations
import generate as gen
from generate import DATA, SEED, Path, read, Grammar, check, File, physical, sys


class Plan:
    def __init__(self, g):
        self.g = g
        self.keys = gen.ordered(g.sides)
        self.links = sorted((gen.tag(a),gen.tag(b)) for a,b in g.links)
        self.inputs = "Choices" if any("," in key for key in self.keys) else "Inputs"
        self.kind, self.width, self.weight, self.pure = [], [], [], []
        self.parts, self.proofs = {}, {}
        self.lines = []

    def make(self, key, width, size, tag, text):
        if key in self.parts:
            return self.parts[key]
        i = len(self.width)
        self.width.append(width)
        self.weight.append(size)
        self.pure.append(tag)
        self.kind.append(key)
        self.parts[key] = i
        arg = "s" if key[0] != "seed" else "_s"
        self.lines.append(f"noncomputable def u{i} ({arg} : {self.inputs} pal) : Piece pal {width} := {text}")
        return i

    def seed(self, a):
        t = {1:0, 2:1, 3:1}.get(a,2)
        label = ["Tint.e","Tint.o","Tint.star"][t]
        pf = "(Or.inl rfl)" if t==2 else "(Factor.has (by decide +kernel))"
        expr = f"initial pal (Seeds.fs {a}) (Seeds.good {a} (by decide)) {label} {pf}"
        return self.make(("seed",a),1,len(SEED[a]),t,expr)

    def side(self, op, name):
        k=int(name.split(',')[0])
        code=gen.tag(name)
        j,q = self.g.sides[name]
        return self.make((op,code),k,q if op=="outside" else j-q,2,f"{op} s.b{code}")

    def prod(self,i,j):
        a,b=self.pure[i],self.pure[j]
        return self.make(("product",i,j),self.width[i]+self.width[j],
                         self.weight[i]*self.weight[j],2 if max(a,b)==2 else a^b,
                         f"tile (u{i} s) (u{j} s)")

    def row(self, ids):
        if len(ids)==1:
            return ids[0]
        return self.prod(ids[0],self.row(ids[1:]))

    def union(self, ids):
        if len(ids)==1:
            return ids[0]
        mid=len(ids)//2
        i,j=self.union(ids[:mid]),self.union(ids[mid:])
        check(self.width[i]==self.width[j], "union alignment")
        cross=self.cert(i,j)
        return self.make(("union",i,j),self.width[i],self.weight[i]+self.weight[j],
                         self.pure[i] if self.pure[i]==self.pure[j] else 2,
                         f"glue (u{i} s) (u{j} s) {cross}")

    @cache
    def state(self,i):
        if i in self.g.leaves:
            op,name=self.g.leaves[i]
            return self.seed(name) if op=="base" else self.side(op,name)
        value=self.union([self.row([self.state(v) for v in row]) for row in self.g.rows[i]])
        check(self.weight[value]==self.g.weights[i],"bad macro mass")
        return value

    def trie(self,rows,j=0):
        # All occurrences of each first letter share a suffix language.
        # Conversely group first letters with equal suffix languages.
        if j+1==len(rows[0]):
            return self.union(sorted(self.state(u[j]) for u in rows))
        by_label=defaultdict(list)
        for u in rows:
            by_label[u[j]].append(u)
        by_tail=defaultdict(list)
        for x in sorted(by_label):
            by_tail[self.trie(by_label[x],j+1)].append(self.state(x))
        return self.union(sorted(self.prod(self.union(sorted(xs)),y) for y,xs in by_tail.items()))

    @cache
    def rule(self,i,j):
        if i==j or self.width[i]!=self.width[j]:
            return None
        a,b=self.kind[i],self.kind[j]
        if a[0]==b[0]=="seed":
            if not (physical(SEED[a[1]])[0] & physical(SEED[b[1]])[1]):
                return 'seed'
        if (a[0],b[0])==("outside","inside") and (a[1],b[1]) in self.links:
            return 'forward'
        if (a[0],b[0])==("inside","outside") and (b[1],a[1]) in self.links:
            return 'flip'
        if (a[0],b[0])==("outside","inside") and a[1]==b[1]:
            return 'partners'
        if (a[0],b[0])==("inside","outside") and a[1]==b[1]:
            return 'flip'
        if a[0]=="outside" and self.pure[j]==0:
            return 'outside'
        if b[0]=="outside" and self.pure[i]==0:
            return 'flip'
        if self.g.odd and self.pure[i]==0 and self.pure[j]==1:
            return 'opposite'
        if self.g.odd and self.pure[i]==1 and self.pure[j]==0:
            return 'flip'
        if a[0]=="union":
            return 'left' if self.rule(a[1],j) and self.rule(a[2],j) else None
        if b[0]=="union":
            return 'right' if self.rule(i,b[1]) and self.rule(i,b[2]) else None
        if a[0]==b[0]=="product" and self.width[a[1]]==self.width[b[1]]:
            if self.rule(a[1],b[1]):
                return 'first'
            if self.rule(a[2],b[2]):
                return 'second'
        return None

    @cache
    def label(self,i):
        key=self.kind[i]
        t=["Tint.e","Tint.o","Tint.star"][self.pure[i]]
        check(self.pure[i]!=2, "mixed cell in parity proof")
        if key[0]=="seed":
            return f"(initial_mark (u{i} s) rfl)"
        a,b=key[1:]
        left,right=self.label(a),self.label(b)
        op="mul_mark" if key[0]=="product" else f"glue_mark {self.cert(a,b)}"
        self.lines.append(f"theorem tag{i} (s : {self.inputs} pal) : Mark (u{i} s) {t} := {op} {left} {right}")
        return f"(tag{i} s)"

    def cert(self,i,j):
        if (i,j) in self.proofs:
            return self.proofs[i,j]
        if (j,i) in self.proofs:
            return f"(flip {self.proofs[j,i]})"
        a,b=self.kind[i],self.kind[j]
        rule=self.rule(i,j)
        check(rule is not None, f"no proof for {i} {j} {a} {b}")
        if rule=='flip':
            return f"(flip {self.cert(j,i)})"
        if rule=='seed':
            p=f"Factor.cross (Seeds.good {a[1]} (by decide)) (Seeds.good {b[1]} (by decide)) (by decide +kernel)"
        elif rule=='opposite':
            p=f"opposite_marks {self.label(i)} {self.label(j)}"
        elif rule=='partners':
            p=f"sides s.b{a[1]}"
        elif rule=='forward':
            p=f"s.agree{a[1]}"
        elif rule=='outside':
            p=f"marked_avoid palette s.b{a[1]} {self.label(j)}"
        elif rule=='left':
            p=f"glueLeft {self.cert(a[1],a[2])} {self.cert(a[1],j)} {self.cert(a[2],j)}"
        elif rule=='right':
            p=f"glueRight {self.cert(b[1],b[2])} {self.cert(i,b[1])} {self.cert(i,b[2])}"
        else:
            c=1 if rule=='first' else 2
            p=(f"Seven.{rule} (u{a[1]} s) (u{a[2]} s) (u{b[1]} s) (u{b[2]} s) "
               f"{self.cert(a[c],b[c])}")
        name=f"z{i}_{j}"
        self.lines.append(f"theorem {name} (s : {self.inputs} pal) : Sep (u{i} s) (u{j} s) := {p}")
        self.proofs[i,j]=f"({name} s)"
        return self.proofs[i,j]

    def write(self,root):
        check(self.width[root]==140 and self.weight[root]==self.g.mass,"bad trie")
        chunk=800
        deps=["Seeds","Pieces"]+(["Opposite"] if self.g.odd else [])
        if self.inputs=="Choices":
            decl=File("Choices","Seven",["Pieces"])
            decl("structure Choices (p : Palette) where")
            for key in self.keys:
                decl(f"  b{gen.tag(key)} : Side p {int(key.split(',')[0])}")
            for a,b in self.links:
                decl(f"  agree{a} : Sep (outside b{a}) (inside b{b})")
            decl.end()
            deps.append("Choices")
            if len(self.keys)>10:
                deps.append("Marks")
        for i in range(0,len(self.lines),chunk):
            name=f"Assembly{i//chunk:02}"
            out=File(name,"Seven.A",deps+(["Marks"] if i==2*chunk else []))
            for entry in self.lines[i:i+chunk]:
                out(entry)
            out.end()
            deps=[name]
        out=File("Assembly","Seven",deps)
        out(f"noncomputable def construction (s : {self.inputs} pal) := A.u{root} s")
        out(f"""theorem universal (s : {self.inputs} pal) : ∃ f : Fin (construction s).weight → Fin 700 → Fin 7,
    ∀ i j, i ≠ j → ∃ k, 1 < dist (f i k) (f j k) := finish (construction s) rfl""")
        out.end()
        print("pieces",len(self.width),"separation theorems",len(self.proofs),"modules",deps,flush=True)


    def prove_weights(self,root,public=()):
        """Small local equalities keep the arithmetic independent of trie depth."""
        out=File("Mass","Seven",["Assembly","Weights"])
        out("open Seven.A")
        out(f"structure Fits (s : {self.inputs} pal) : Prop where")
        for key in self.keys:
            k=gen.tag(key)
            j,q=self.g.sides[key]
            out(f"  out{k} : Weighs (outside s.b{k}) {q}")
            out(f"  inn{k} : Weighs (inside s.b{k}) {j-q}")
        for i,(kind,*args) in enumerate(self.kind):
            arg='h'
            if kind=='seed':
                arg='_h'
                proof='rfl'
            elif kind in ('inside','outside'):
                proof=f"h.{'inn' if kind=='inside' else 'out'}{args[0]}"
            else:
                a,b=args
                lemma = 'product_weight' if kind=='product' else f'union_weight {self.cert(a,b)}'
                proof=f"{lemma} (w{a} s h) (w{b} s h)"
            out(f"private theorem w{i} (s : {self.inputs} pal) ({arg} : Fits s) : "
                f"Weighs (u{i} s) {self.weight[i]} := {proof}")
        for i in sorted(public):
            out(f"theorem known{i} (s : {self.inputs} pal) (h : Fits s) : "
                f"Weighs (u{i} s) {self.weight[i]} := w{i} s h")
        out(f"theorem population (s : {self.inputs} pal) (h : Fits s) : "
            f"(construction s).weight = {self.weight[root]} := w{root} s h")
        out.end()


def endpoint(g,proof):
    pins=read(DATA/"comparison.json")
    keys=gen.ordered(g.sides)
    structure="Choices" if any("," in key for key in keys) else "Inputs"
    oriented=sorted(g.links)
    out=File("Endpoint","Seven",["Tally" if g.fillings else "Mass",*["Book"+gen.tag(i) for i in keys],
                                 *["Direction"+a for a,b in oriented]])
    # Convert the book-level hypothesis into piece-level separation while
    # the languages are variables. Unfolding a concrete filter here would
    # attempt to reduce a very large list during definitional equality.
    if oriented:
        out("""private theorem supply_link {p : Palette} {d : Nat} (a b : Book)
    (ja qa jb qb : Nat) (ha : SplitProof p d a ja qa) (hb : SplitProof p d b jb qb)
    (h : Cross (out p.side a) (inn p.side b)) :
    Sep (outside (⟨a, ja, qa, ha⟩ : Side p d)) (inside (⟨b, jb, qb, hb⟩ : Side p d)) := h
""")
    out(f"noncomputable def supply : {structure} pal := ⟨")
    for key in keys:
        j,q=g.sides[key]
        k=gen.tag(key)
        out(f"  ⟨Book{k}.words, {j}, {q}, Book{k}.result⟩"+("," if oriented or key!=keys[-1] else "⟩"))
    for i,(a,b) in enumerate(oriented):
        ka,kb=gen.tag(a),gen.tag(b)
        ja,qa=g.sides[a]
        jb,qb=g.sides[b]
        out(f"  @supply_link pal {a} Book{ka}.words Book{kb}.words {ja} {qa} {jb} {qb} "
            f"Book{ka}.result Book{kb}.result D{a}.result"+("," if i+1<len(oriented) else "⟩"))
    out(f"def M : Nat := {g.mass}")
    out(f"def K : Nat := {pins['M']}")
    scaled=int(proof['lower'].replace(".",""))
    out(f"def decimal : Nat := {scaled}")
    out("""theorem encoded : ∃ f : Fin M → Fin 700 → Fin 7, ∀ i j, i ≠ j →
    ∃ k, 1 < dist (f i k) (f j k) := by
  have h : Fits supply := by constructor <;> rfl
  exact finish (construction supply) (population supply h)

theorem better : K^700 < M^700 :=
  Nat.pow_lt_pow_left (by decide +kernel : K < M) (by decide)

theorem bracket :
    decimal^700 < M * 10^21000 ∧ M * 10^21000 < (decimal+1)^700 := by decide +kernel""")
    out.end()


if __name__=="__main__":
    gen.DEST=Path(sys.argv[1])
    gen.DEST.mkdir(exist_ok=True,parents=True)
    proof=read(Path(sys.argv[2]) if len(sys.argv)>2 else DATA/"verified.json")
    copies=proof.get('copies',[])
    if 'copy_summary' in proof:
        copies=read(DATA/"code.json.gz")["copies"]
        check([[i,j,len(p),len(o)] for i,j,p,o in copies]==proof["copy_summary"],'copy summary')
    g=Grammar(proof["side_counts"],proof.get("switches",[]),proof.get("variants"),
              proof.get("links",[]),copies)
    obj=Plan(g)
    # Build the earlier placement first. Its product and separation
    # lemmas can be shared across the two placements, including across
    # resumed builds. Only the final trie supplies the claimed code.
    if len(proof['side_counts'])==10 and len(copies)>25:
        base=read(DATA/'earlier.json.gz')
        old=Grammar(proof["side_counts"],proof["switches"],proof["variants"],
                    proof["links"],base["copies"])
        check(old.mass==int(base["M"]),"earlier placement")
        obj.g=old
        first=obj.trie(old.final)
        check(obj.weight[first]==old.mass, "earlier trie")
        obj.state.cache_clear()
        obj.g=g
    check(g.mass==int(proof["M"]),"expected population")
    if len(copies)==39:
        from paired import hybrid_class
        from interior import validate
        from renewal import verify_both
        verify_both(g)
        validate(g,read(DATA/'interior.json'))
        root=obj.trie(g.final)
        dual=hybrid_class(Plan)(obj)
        direct=dual.trie(g.direct_final)
        last=dual.trie(g.template_final)
        interior=dual.trie(g.interior_rows)
        from forest import install
        install(g,read(DATA/'forest.json'))
        tree=dual.trie(g.forest_rows)
        starter=obj.union([obj.seed(i) for i in (1,2,3)])
        obj.write(root)
        obj.prove_weights(root,dual.used|{starter})
        dual.write(last,starter,direct,interior,tree)
    else:
        root=obj.trie(g.final)
        obj.write(root)
        obj.prove_weights(root)
    endpoint(g,proof)
