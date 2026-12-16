"""Template proof generator. The ordinary proof supplies separated atoms."""
from functools import cache
from math import gcd
from itertools import zip_longest
from generate import File, check


def hybrid_class(Plan):
    class Combined(Plan):
        def __init__(self, parent):
            super().__init__(parent.g)
            self.boundary = parent
            self.layers = []
            self.used = set()
            self.stride = gcd(*(self.g.widths[u]//5 for u in self.g.fillings))

        def make(self, key, width, size, tag, text):
            if key in self.parts:
                return self.parts[key]
            op,*args = key
            if op in ('rigid','empty'):
                i, = args
                self.used.add(i)
                if op=='rigid':
                    v = [size]
                    text = f'Dual.exactPart (A.u{i} s)'
                else:
                    n,r = divmod(width,self.stride)
                    check(n and r==0,'hole width')
                    v = [0]*n+[1]
                    text = f'Dual.hole (A.u{i} s)'
            else:
                i,j = args
                a,b = self.layers[i],self.layers[j]
                if op=='product':
                    v = [0]*(len(a)+len(b)-1)
                    for r,x in enumerate(a):
                        for c,y in enumerate(b):
                            v[r+c] += x*y
                    text = 'Dual.'+text
                else:
                    v = [x+y for x,y in zip_longest(a,b,fillvalue=0)]
                    text = 'Dual.'+text
            num = len(self.width)
            self.layers.append(v)
            self.width.append(width)
            self.weight.append(size)
            self.pure.append(2)
            self.kind.append(key)
            self.parts[key]=num
            self.lines.append(f"noncomputable def u{num} (s : {self.inputs} pal) : Dual pal {width} := {text}")
            return num

        @cache
        def state(self,i):
            if self.g.widths[i]==175 and i not in self.g.fillings:
                return self.union([self.row([self.state(v) for v in r]) for r in self.g.rows[i]])
            direct = self.g.fillings.get(i,i)
            idx = self.boundary.state(direct)
            return self.make(('rigid' if i==direct else 'empty',idx),self.g.widths[i]//5,
                             self.g.weights[i],2,None)

        @cache
        def rule(self,i,j):
            if i==j or self.width[i]!=self.width[j]:
                return None
            a,b=self.kind[i],self.kind[j]
            if a[0]==b[0]=='rigid':
                return 'basic' if self.boundary.rule(a[1],b[1]) else None
            if a[0]=='union':
                return 'left' if self.rule(a[1],j) and self.rule(a[2],j) else None
            if b[0]=='union':
                return 'right' if self.rule(i,b[1]) and self.rule(i,b[2]) else None
            if a[0]==b[0]=='product' and self.width[a[1]]==self.width[b[1]]:
                if self.rule(a[1],b[1]):
                    return 'first'
                if self.rule(a[2],b[2]):
                    return 'second'
            return None

        def cert(self,i,j):
            if (i,j) in self.proofs:
                return self.proofs[i,j]
            if (j,i) in self.proofs:
                return f'(Dual.flip {self.proofs[j,i]})'
            a,b=self.kind[i],self.kind[j]
            rule=self.rule(i,j)
            check(rule, f'missing template separation {i} {j} {a} {b}')
            if rule=='basic':
                cross=self.boundary.cert(a[1],b[1])
                import re
                cross=re.sub(r'\bz(\d+_\d+)',r'A.z\1',cross)
                expr=f'Dual.exactSep {cross}'
            elif rule=='left':
                expr=f'Dual.glueLeft {self.cert(a[1],a[2])} {self.cert(a[1],j)} {self.cert(a[2],j)}'
            elif rule=='right':
                expr=f'Dual.glueRight {self.cert(b[1],b[2])} {self.cert(i,b[1])} {self.cert(i,b[2])}'
            else:
                k=1 if rule=='first' else 2
                expr=(f'Dual.{rule} (u{a[1]} s) (u{a[2]} s) (u{b[1]} s) (u{b[2]} s) '
                      f'{self.cert(a[k],b[k])}')
            name=f'z{i}_{j}'
            self.lines.append(f'theorem {name} (s : {self.inputs} pal) : Dual.Sep (u{i} s) (u{j} s) := {expr}')
            self.proofs[i,j]=f'({name} s)'
            return self.proofs[i,j]

        def write(self,root,starter,direct):
            check(self.width[root]==70 and self.weight[root]==self.g.template_mass,'template mass')
            check(self.g.template_coeff=={i*self.stride*5:z for i,z in enumerate(self.layers[root]) if z},
                  'template coefficients')
            check(self.width[direct]==70 and self.weight[direct]==self.g.direct_mass,'direct mass')
            check(self.g.direct_coeff=={i*self.stride*5:z for i,z in enumerate(self.layers[direct]) if z},
                  'direct coefficients')
            deps=['Assembly','Dual']
            for i in range(0,len(self.lines),800):
                name=f'Families{i//800:02}'
                out=File(name,'Seven.T',deps)
                for text in self.lines[i:i+800]:
                    out(text)
                out.end()
                deps=[name]
            out=File('Tally','Seven.T',[*deps,'Mass'])
            for i,(op,*args) in enumerate(self.kind):
                if op=='rigid':
                    formula=f'Dual.concrete (known{args[0]} s h)'
                elif op=='empty':
                    formula=f'Dual.freePart {self.stride} {self.width[i]//self.stride} (known{args[0]} s h)'
                else:
                    a,b=args
                    expr='Dual.times_size' if op=='product' else f'Dual.join_size {self.cert(a,b)}'
                    formula=f'{expr} (w{a} s h) (w{b} s h)'
                out(f'private theorem w{i} (s : {self.inputs} pal) (h : Fits s) : '
                    f'Dual.Tally {self.stride} (u{i} s) {self.weight[i]} {self.layers[i]} := {formula}')
            out(f'def original : Template.Histogram := {self.layers[direct]}')
            out(f'noncomputable def direct (s : {self.inputs} pal) : Dual pal 70 := u{direct} s')
            out(f'theorem direct_tally (s : {self.inputs} pal) (h : Fits s) : '
                f'Dual.Tally {self.stride} (direct s) {self.g.direct_mass} original := w{direct} s h')
            out(f'def profile : Template.Histogram := {self.layers[root]}')
            out(f'noncomputable def result (s : {self.inputs} pal) : Dual pal 70 := u{root} s')
            out(f'theorem sizes (s : {self.inputs} pal) (h : Fits s) : '
                f'Dual.Tally {self.stride} (result s) {self.g.template_mass} profile := w{root} s h')
            out(f'noncomputable def start (s : {self.inputs} pal) : Piece pal 1 := A.u{starter} s')
            out(f'theorem start_size (s : {self.inputs} pal) (h : Fits s) : '
                f'(start s).book.length = 367 := (start s).size.trans (known{starter} s h)')
            out.end()
            print('dual pieces',len(self.width),'cross proofs',len(self.proofs),'modules',deps,flush=True)
    return Combined
