"""Precompute common domains for the search. The kernel checks every row."""

from pathlib import Path
from discover import MARKS, BINARY, SOURCE, Model
from generate_charts import choose_tree


def emit(m, width, power, name, letter, code, cap):
    model = Model(m,width,power)
    n = len(m) if m == SOURCE else 2
    base = f"domains {code} {name}Cuts.cfg {name.lower()}Board {cap}"
    lines = [f"""import Carrier
import {name}Cuts
import BoardData

/- Cache of repeated guard domains. Each proposed list is compared to
   the exact definition used in the search completeness theorem. -/

namespace FormulaAvoidability.B5.Marked.{name}Options

open Descent

set_option maxHeartbeats 0
set_option maxRecDepth 26000

private def plain : Guard (Fin {n}) → Domain := {base}

private def equal (x y : Domain) : Prop :=
  x.frozen = y.frozen ∧ x.first = y.first ∧ x.last = y.last

private instance (x y : Domain) : Decidable (equal x y) := by
  unfold equal
  infer_instance

private theorem same {{x y : Domain}} (h : equal x y) : x = y := by
  cases x
  cases y
  exact Domain.mk.injEq _ _ _ _ _ _ |>.mpr h
"""]
    labels = {}
    for j,domain in enumerate(model.base):
        for i,s in enumerate(domain):
            l,bits = model.piece(s)
            c = 0 if not j else MARKS.index(s[-1] if j==1 else s[0])
            label = f"event{j}_{i}"
            labels[j,s]=label
            lines.append(f"private def {label} : Event := ⟨{c},⟨{l},{hex(bits)}⟩⟩")

    def save(key, ident):
        entries = []
        for j,domain in enumerate(model.domain(key)):
            entries.append("["+",".join(labels[j,s] for s in domain)+"]")
        lines.append("private def "+ident+" : Domain := ⟨\n    "+",\n    ".join(entries)+"⟩\n")

    save('*','empty')
    for a in range(n):
        for b in range(n):
            save('+'+str(a)+str(b),f"guard{a}{b}")
    selector = choose_tree([f"guard{a}{b}" for a in range(n) for b in range(n)])
    lines.append(f"""private def pair (a b : Fin {n}) : Domain :=
  let i := a.val * {n} + b.val
  {selector}

private theorem empty_ok : empty = plain blankGuard := same (by decide +kernel)

private theorem pair_ok : ∀ a b : Fin {n}, equal (pair a b) (plain (pinned a b)) := by
  decide +kernel
""")
    if n==5:
        lines.append("""def table (g : Guard Letter) : Domain :=
  match g with
  | ⟨false, none, []⟩ => empty
  | ⟨false, some (a,b), []⟩ => pair a b
  | other => plain other

theorem table_ok (g : Guard Letter) : table g = plain g := by
  obtain ⟨b,u,p⟩ := g
  cases b with
  | true => rfl
  | false =>
    cases p with
    | cons => cases u <;> rfl
    | nil =>
      cases u with
      | none => exact empty_ok
      | some p => exact same (pair_ok p.1 p.2)
""")
    else:
        save('1','single')
        for a in range(n):
            for b in range(n):
                save('?'+str(a)+str(b),f"ext{a}{b}")
        lines.append("""private def flip (v : Fin 2) : Fin 2 := if v=0 then 1 else 0

private def extension (a b : Fin 2) : Domain :=
  if a.val=0 then (if b.val=0 then ext00 else ext01)
  else if b.val=0 then ext10 else ext11

private theorem single_ok : single = plain {unit:=true} := same (by decide +kernel)

private theorem ext_ok : ∀ a b : Fin 2, equal (extension a b)
    (plain {pairs:=[(a,b),(flip a,flip b)]}) := by
  decide +kernel

private def more (p : List (Fin 2 × Fin 2)) : Domain :=
  match p with
  | [] => empty
  | (a,b) :: rest =>
    if rest = [(flip a,flip b)] then extension a b
    else plain {pairs:=(a,b)::rest}

private theorem more_ok (p : List (Fin 2 × Fin 2)) :
    more p = plain {pairs:=p} := by
  cases p with
  | nil => exact empty_ok
  | cons e rest =>
    obtain ⟨a,b⟩ := e
    rw [more]
    split
    · rename_i eq
      subst rest
      exact same (ext_ok _ _)
    · rfl

def table (g : Guard (Fin 2)) : Domain :=
  match g with
  | ⟨false, none, p⟩ => more p
  | ⟨false, some (a,b), []⟩ => pair a b
  | ⟨true, none, []⟩ => single
  | other => plain other

theorem table_ok (g : Guard (Fin 2)) : table g = plain g := by
  obtain ⟨b,u,p⟩ := g
  cases b with
  | true =>
    cases u with
    | some => cases p <;> rfl
    | none =>
      cases p with
      | nil => exact single_ok
      | cons => rfl
  | false =>
    cases u with
    | none => exact more_ok p
    | some e =>
      cases p with
      | nil => exact same (pair_ok e.1 e.2)
      | cons => rfl
""")
    lines.append("#print axioms table_ok\n\nend FormulaAvoidability.B5.Marked."+name+"Options\n")
    Path(name+"Options.lean").write_text('\n'.join(lines), encoding="utf-8")


if __name__ == "__main__":
    emit(SOURCE,3,14,"Source","Letter","source",44)
    emit(BINARY,10,13,"Binary","Bit","codingOne",100)
