"""Emit compact path/incidence witnesses for the two fixed-factor lower bounds."""
from itertools import combinations
from factor_extension import three_edges, three_matching, three_word, petersen, spokes, four_word

print("""import Std

namespace FactorExtension
abbrev Edge := Nat × Nat

def touches (es : Array Edge) (e v : Nat) : Prop :=
  (es[e]?.map Prod.fst = some v) ∨ (es[e]?.map Prod.snd = some v)

def joins (es : Array Edge) (e u v : Nat) : Prop :=
  es[e]? = some (u,v) ∨ es[e]? = some (v,u)

structure Star (es : Array Edge) (c : Nat → Nat) : Prop where
  proper : ∀ e f v, e ≠ f → touches es e v → touches es f v → c e ≠ c f
  window : ∀ u v w x y a b d e : Nat,
    [u,v,w,x].Nodup → (y = u ∨ y ∉ [u,v,w,x]) →
    joins es a u v → joins es b v w → joins es d w x → joins es e x y →
    c a ≠ c d ∨ c b ≠ c e
""")


print("""private theorem collision : ∀ a b c d e : Fin 4,
    (a == b || a == c || a == d || a == e || b == c || b == d || b == e ||
     c == d || c == e || d == e) = true := by decide

private theorem noFive : ∀ a b c d e : Fin 4,
  a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e →
  c ≠ d → c ≠ e → d ≠ e → False := by
  intro a b c d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h := collision a b c d e
  simp_all

private def down (x : Fin (k+4)) (_ : k ≤ x.val) : Fin 4 :=
  ⟨x.val-k, by have := x.isLt; omega⟩

private theorem separate (x y : Fin (k+4)) (hx : k ≤ x.val) (hy : k ≤ y.val)
    (hn : x.val ≠ y.val) : down x hx ≠ down y hy := by
  intro eq
  have he := congrArg Fin.val eq
  change x.val-k = y.val-k at he
  omega
""")

def witnesses(edges):
    for e, f in combinations(range(len(edges)), 2):
        for v in set(edges[e]) & set(edges[f]):
            yield [(e,f)], f'h.proper {e} {f} {v} (by decide) ' + ' '.join(['(by unfold touches; decide)']*2)
    def walk(path, steps):
        if len(steps) == 4:
            a,b,c,d = steps
            args = ' '.join(map(str,path+steps))
            yield [(a,c),(b,d)], f'h.window {args} (by decide) (by decide) ' + ' '.join(['(by unfold joins; decide)']*4)
            return
        for i, (a,b) in enumerate(edges):
            if path[-1] in (a,b):
                v = a+b-path[-1]
                if v not in path or (len(steps)==3 and v==path[0]):
                    yield from walk(path+[v], steps+[i])
    for v in sorted({v for e in edges for v in e}):
        yield from walk([v],[])


def emit(label, factor, matching, word):
    k = len(set(word))
    edges = factor+matching
    print(f'namespace {label}')
    print('def es : Array Edge := #['+', '.join(f'({u},{v})' for u,v in edges)+']')
    print('def fixed : Array Nat := #['+', '.join(map(str,word))+']')
    print(f'def color (f : Nat → Fin {k+4}) (e : Nat) : Nat :=')
    print('  if e < 10 then fixed[e]! else (f (e-10)).val')
    print('private theorem floorBound (z : Nat) ' +
          ' '.join(f'(h{c} : z ≠ {c})' for c in range(k)) +
          f' : {k} ≤ z := by omega')
    print(f'theorem lower (f : Nat → Fin {k+4}) : ¬ Star es (color f) := by\n  intro h')
    seen = set()
    for pairs, witness in witnesses(edges):
        if any(a<10 and b<10 and word[a]!=word[b] for a,b in pairs):
            continue
        remaining = [p for p in pairs if max(p)>=10]
        if len(remaining)!=1:
            continue
        a,b = sorted(remaining[0])
        key = (('old',word[a],b) if a<10 else ('pair',a,b))
        if key in seen:
            continue
        seen.add(key)
        def term(e):
            return str(word[e]) if e<10 else f'(f {e-10}).val'
        if a<10:
            name = f'old{b-10}_{word[a]}'
            target = f'{term(b)} ≠ {term(a)}'
        else:
            name = f'diff{a-10}_{b-10}'
            target = f'{term(a)} ≠ {term(b)}'
        print(f'  have {name} : {target} := by')
        print(f'    intro eq\n    have t := {witness}')
        print('    change '+' ∨ '.join(f'{term(u)} ≠ {term(v)}' for u,v in pairs)+' at t')
        print('    simp [eq] at t')
    assert len(seen)==5*k+10
    for i in range(5):
        print(f'  have lo{i} := floorBound (f {i}).val '+
              ' '.join(f'old{i}_{c}' for c in range(k)))
    print('  apply noFive '+' '.join(f'(down (f {i}) lo{i})' for i in range(5)))
    for i,j in combinations(range(5),2):
        print(f'  · exact separate _ _ _ _ diff{i}_{j}')
    print('#print axioms lower\nend '+label)

emit('Three',three_edges,three_matching,three_word)
emit('Four',petersen,spokes,four_word)
print('end FactorExtension')
