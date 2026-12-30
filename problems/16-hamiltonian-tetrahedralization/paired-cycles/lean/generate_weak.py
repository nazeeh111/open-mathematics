#!/usr/bin/env python3
"""Generate and verify the Lean sources for P, S and T.

Nothing computed here is imported as a theorem. Every selected sign,
projected packet, deduction, cancellation and route is checked by Lean.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from itertools import combinations, product
from pathlib import Path

from weak_routes import PATTERN, signs, bit, route_module

ROOT = Path(__file__).resolve().parent
VALUES = (-1, 0, 1)
NAME = {-1:"neg",0:"zero",1:"pos"}
POSITION = ("left", "middle", "right")


def qname(q):
    return " ".join(q)


def good(x, y, z):
    return (x!=z or y==x) and (x!=0 or y==z) and (z!=0 or x==y)


def implications(m):
    """Generate sound two-sign inferences on packet triples.

    Each pair of known signs fixes the third or permits all three values.
    The Lean proof checks the uniqueness of every inference it actually uses.
    """
    rules = defaultdict(list)
    for five in combinations("0123456"[:m],5):
        packet = list(map("".join,combinations(five,4)))
        for ijk in combinations(range(5),3):
            t = tuple(packet[j] for j in ijk)
            for hole in range(3):
                fixed = [i for i in range(3) if i!=hole]
                u,v = [t[j] for j in fixed]
                for a,b in product(VALUES,repeat=2):
                    g = [a,b]
                    g.insert(hole,None)
                    possible = []
                    for s in VALUES:
                        g[hole] = s
                        if good(*g):
                            possible.append(s)
                    if len(possible)==1:
                        fact = (t[hole],possible[0],"".join(five),
                                "".join(map(str,ijk)),hole,u,v)
                        rules[u,a].append((v,b,fact))
                        rules[v,b].append((u,a,fact))
                    else:
                        assert len(possible)==3
    return rules


def flat_conjunction(m, tail=""):
    # Below uses descending order, from the largest index inward.
    if len(tail)==4:
        return "h"+tail
    if not m:
        return "trivial"
    parts=[flat_conjunction(i,str(i)+tail) for i in reversed(range(m))]
    sep=", " if sum(map(len,parts))<68 else ",\n"+"  "*(5-len(tail))
    return "⟨"+sep.join(parts+["trivial"])+"⟩"


@dataclass
class Tree:
    needed: set
    facts: list
    head: str
    children: tuple


def choose(active, free):
    """Prefer nearly complete templates, then a fixed tie-breaking order."""
    score = Counter()
    for r in active:
        for x in r:
            score[x] += 100**(4-len(r))
    priority = "0123 0346 0146 0134 0124 0256 1236 0145 1235".split()
    order = priority + sorted(free)
    return max((q for q in order if q in free),key=score.__getitem__)


def make_tree(m):
    rules = implications(m)
    coords = set(map("".join,combinations("0123456"[:m],4)))
    options = []
    for tag in ("P" if m==5 else "ST"):
        for i,s in product(range(m),(-1,1)):
            qs = signs(tag,i,s)
            if tag=="T":
                qs += signs(tag,(i+1)%7,-s)
            options.append((tag,i,s,qs))

    def reduce_facts(facts, keep):
        used=[]
        keep=set(keep)
        for r in reversed(facts):
            j,s,five,ijk,hole,u,v = r
            if j in keep:
                used.append(r)
                keep.remove(j)
                keep.update((u,v))
        return keep, list(reversed(used))

    def solve(w, newest):
        queue = deque(newest)
        facts = []
        while queue:
            t=queue.popleft()
            for u,s,fact in rules[t,w[t]]:
                if w.get(u)!=s: continue
                q,v,five,ijk,hole,a,b=fact
                if q in w:
                    if w[q]!=v:
                        keep,used=reduce_facts(facts,[q,a,b])
                        proof=(f"False.elim ((by decide : {NAME[w[q]]} ≠ {NAME[v]}) "
                               f"(h{q}.symm.trans ({POSITION[hole]} p{five}.p{ijk} "
                               f"h{a} h{b} (by decide))))")
                        return Tree(keep,used,proof,())
                    continue
                w[q]=v
                facts.append(fact)
                queue.append(q)

        active=[]
        leaves=[]
        for tag,i,s,terms in options:
            if any(q in w and w[q]!=v for q,v,odd in terms):
                continue
            need=[q for q,v,odd in terms if q not in w]
            if need:
                active.append(need)
            else:
                keep,used=reduce_facts(facts,[q for q,_,_ in terms])
                args=["congrArg opposite h"+q if odd else "h"+q for q,v,odd in terms]
                body="⟨"+", ".join(args)+"⟩"
                if m==7:
                    if tag=="S":
                        body="Or.inl "+body
                    else:
                        body=("Or.inr ⟨⟨"+", ".join(args[:4])+"⟩,\n    ⟨"+
                              ", ".join(args[4:])+"⟩⟩")
                leaf=f"Or.inr ⟨{i}, {bit(s)}, bound{i}, {body}⟩"
                leaves.append(Tree(keep,used,leaf,()))
        if leaves:
            return min(leaves,key=lambda node:len(node.facts))
        if coords==set(w):
            if any(w.values()):
                raise ValueError("No template for "+str(w))
            keep,used=reduce_facts(facts,coords)
            expr=flat_conjunction(m)
            return Tree(keep,used,f"Or.inl (allZero (w := w) (m := {m}) {expr})",())

        q=choose(active,coords-set(w))
        branches=tuple(solve(w|{q:s},[q]) for s in VALUES)
        keep,used=reduce_facts(facts,set().union(*(node.needed for node in branches))-{q})
        return Tree(keep,used,q,branches)

    root=solve({},[])
    assert not root.needed
    return root


def rule_name(hole,a,b):
    return POSITION[hole]+NAME[a].capitalize()+NAME[b].capitalize()


def rules_header(rules):
    # Reuse each closed three-sign implication throughout the tree.
    lines=[]
    for hole,a,b,s in sorted(rules):
        u,v=[x for j,x in enumerate('xyz') if j!=hole]
        name=rule_name(hole,a,b)
        lines+=[f"private theorem {name} {{x y z : Sign}} (t : triple x y z = true)",
                f"    (a : {u} = {NAME[a]}) (b : {v} = {NAME[b]}) : {'xyz'[hole]} = {NAME[s]} :=",
                f"  {POSITION[hole]} t a b (by decide)",""]
    return lines


def print_tree(tree, indent, stats, known, rules):
    lines=[]
    known=dict(known)
    for q,v,five,ijk,hole,a,b in tree.facts:
        stats["inferred"]+=1
        rules.add((hole,known[a],known[b],v))
        rule=rule_name(hole,known[a],known[b])
        lines.append(indent+f"have h{q} := {rule} p{five}.p{ijk} h{a} h{b}")
        known[q]=v
    if not tree.children:
        stat=("flat" if tree.head.startswith("Or.inl") else
              "conflict" if tree.head.startswith("False") else "hit")
        stats[stat]+=1
        lines.extend(indent+line for line in tree.head.splitlines())
        return lines
    q=tree.head
    stats["split"]+=1
    lines.append(indent+f"splitSign (w {qname(q)})")
    for sub,s in zip(tree.children,VALUES):
        arg=("h" if q in sub.needed else "_h")+q
        lines.append(indent+f"  (fun {arg} =>")
        lines+=print_tree(sub,indent+"    ",stats,known|{q:s},rules)
        lines[-1]+=")"
    return lines


def cover_module(m):
    stats=Counter()
    tree=make_tree(m)
    rules=set()
    body=print_tree(tree,"  ",stats,{},rules)
    print(m,'ternary',dict(stats),flush=True)
    lines=['import WeakRotation', '', '/- Generated by generate_weak.py. -/',
           'namespace PairedCycles.Weak', 'open Sign', '',
           'set_option maxHeartbeats 32000000', 'set_option maxRecDepth 16000', '']
    lines += rules_header(rules)
    for i in range(m):
        if any(f"bound{i}" in line for line in body):
            lines.append(f"private theorem bound{i} : {i} < {m} := by decide")
    if m==7:
        lines += ['', '/-- If no S fits, two adjacent T rotations fit with opposite signs. -/',
                  'def Adjacent7 (w : Word) : Prop :=',
                  '  ∃ i b, i < 7 ∧ (S w i b ∨ (T w i b ∧ T w ((i+1)%7) (!b)))', '',
                  'theorem adjacent7 (w : Word) (p : Packet 7 w) : Flat 7 w ∨ Adjacent7 w :=']
    else:
        lines += ['', '/-- Every legal word either vanishes everywhere or matches a signed rotation. -/',
                  'theorem cover5 (w : Word) (p : Packet 5 w) : Flat 5 w ∨ Covered5 w :=']
    for labels in combinations("0123456"[:m],5):
        five="".join(labels)
        if any("p"+five+"." in row for row in body):
            lines += [f"  have p{five} :=",
                      "    (p "+qname(five)+" (by decide)"*5+").projections"]
    if m==7:
        body += ["", """theorem cover7 (w : Word) (p : Packet 7 w) : Flat 7 w ∨ Covered7 w := by
  cases adjacent7 w p with
  | inl h => exact Or.inl h
  | inr h =>
    obtain ⟨i, s, small, branches⟩ := h
    cases branches with
    | inl a => exact Or.inr ⟨i, s, small, Or.inl a⟩
    | inr a => exact Or.inr ⟨i, s, small, Or.inr a.1⟩

private theorem nextLt : ∀ i : Nat, i < 7 → (i+1)%7 < 7
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | 5, _ => by decide
  | 6, _ => by decide
  | i+7, h => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 7 i) h)

/-- Pick either sign in advance for the T pattern. -/
theorem fixed7 (w : Word) (p : Packet 7 w) (nz : ¬ Flat 7 w) (e : Bool) :
    ∃ i b, i < 7 ∧ (S w i b ∨ T w i e) := by
  obtain ⟨i, s, small, branches⟩ := (adjacent7 w p).resolve_left nz
  cases branches with
  | inl a => exact ⟨i, s, small, Or.inl a⟩
  | inr a =>
    have next : (i+1)%7 < 7 := nextLt i small
    cases s <;> cases e
    · exact ⟨i, false, small, Or.inr a.1⟩
    · exact ⟨(i+1)%7, false, next, Or.inr a.2⟩
    · exact ⟨(i+1)%7, false, next, Or.inr a.2⟩
    · exact ⟨i, false, small, Or.inr a.1⟩"""]
    return "\n".join(lines+body+["","end PairedCycles.Weak",""])


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--check",action="store_true")
    args=ap.parse_args()
    files={"WeakRoute"+t:route_module(t) for t in PATTERN}
    files.update({"WeakCover"+str(m):cover_module(m) for m in (5,7)})
    for name,source in files.items():
        path=ROOT/(name+".lean")
        if args.check:
            if source!=path.read_text():
                raise SystemExit("Stale generated file "+path.name)
        else:
            path.write_text(source)


if __name__=="__main__":
    main()
