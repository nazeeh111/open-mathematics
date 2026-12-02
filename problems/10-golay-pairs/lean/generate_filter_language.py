"""Build the deterministic certificates in FilterLanguage.lean from QuarticBlock.codes.

Run in the lean directory with Python 3. The certificate graph is independently
checked by ordinary Lean kernel reduction. No low_degree.py or external DFA
implementation is imported. Coordinates x,y are encoded as 1=(--), 2=(-+),
3=(+-), 4=(++); absent coordinates use 0.
"""
import re
from ast import literal_eval
from collections import deque
from pathlib import Path

HERE = Path(__file__).resolve().parent
MARK = "-- BEGIN GENERATED QUARTIC STATE CERTIFICATES"


def signs(d):
    return (0, 0) if d == 0 else ((1 if d > 2 else -1), (1 if d in (2, 4) else -1))


def digit(a, b):
    assert a in (-1, 1) and b in (-1, 1)
    return 1 + 2*(a > 0) + (b > 0)


def build(root, w, support, neg_a, neg_b):
    full, proper = set(), {1}
    for outer in range(1, 5):
        p = 1
        for j in range(10):
            scale = signs(outer)[0 if support >> j & 1 else 1]
            a = scale * (1 - 2*((neg_a >> j) & 1))
            b = scale * (1 - 2*((neg_b >> j) & 1))
            p = 5*p + digit(a, b)
            (full if j == 9 else proper).add(p)
    assert len(full) == 4

    def passes(h, d):
        total = 0
        for k in range(5):
            a, b = signs(d)
            total += w[4-k]*a - root*w[k]*b
            h, d = divmod(h, 5)
        return total % 5 == 0

    def shift(h, d):
        return (5*h+d) % 625

    start = (0, 1)
    todo, seen = deque([start]), {start}
    while todo:
        h, p = todo.popleft()
        padstate = h
        for _ in range(4):
            if not passes(padstate, 0):
                break
            padstate = shift(padstate, 0)
        else:
            assert p == 1
        for d in range(1, 5):
            if not passes(h, d):
                continue
            ext = 5*p+d if p else 0
            nxt = (shift(h, d), 1 if ext in full else ext if ext in proper else 0)
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    return sorted(seen)


def generate():
    raw = (HERE/"QuarticBlock.lean").read_text().split("def codes : List Code := [",1)[1].split("def Code.sign",1)[0]
    lines = []
    names = []
    for i, match in enumerate(re.finditer(r"⟨(\d+), (\[[0-9, ]+\]), (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+)⟩", raw)):
        code = f"filterCase{i}"
        tab = f"states{i}"
        root, ws, *masks = match.groups()
        states = build(int(root), literal_eval(ws), *(int(m,16) for m in masks))
        names.append((code, tab, f"verified{i}"))
        lines.extend([f"private def {code} : Code := {match.group(0)}", "",
                      f"private def {tab} : List Entry := ["])
        lines.append(",\n".join("  " + ", ".join(f"({h},{p})" for h,p in states[j:j+6])
                                for j in range(0,len(states),6)))
        lines.extend(["]", "", "set_option maxHeartbeats 0 in",
                      f"private theorem verified{i} : checked {code} {tab} = true := by decide", ""])
    assert len(names) == 16
    lines += ["private def certificates : List (Code × List Entry) := [",
              "  " + ", ".join(f"({code},{tab})" for code,tab,_ in names), "]", "",
              "private theorem same_domain : certificates.map Prod.fst = codes := by rfl", "",
              "private theorem tables_valid : certificates.all (fun (c,t) => checked c t)=true := by",
              "  simp only [certificates,List.all_cons,List.all_nil,",
              "    " + ", ".join(p for _,_,p in names) + ",Bool.and_self]", "",
              "/-- All lengths, all sixteen listed filter/root cases. -/",
              "theorem modular_implies_blocks (c : Code) (hc : c ∈ codes) (w : List Letter)",
              "    (he : modular c w) : ∃ outer : List Letter, w=outer.flatMap (block c) := by",
              "  rw [←same_domain] at hc",
              "  obtain ⟨⟨d,t⟩,mem,eq⟩ := List.mem_map.mp hc",
              "  change d=c at eq", "  subst d",
              "  exact certified_decode c t (List.all_eq_true.mp tables_valid _ mem) w he", "",
              "#print axioms modular_implies_blocks", "-- END GENERATED QUARTIC STATE CERTIFICATES", ""]
    target = HERE/"FilterLanguage.lean"
    before, after = target.read_text().split(MARK,1)
    after = after.split("-- END GENERATED QUARTIC STATE CERTIFICATES",1)[1]
    target.write_text(before + MARK + "\n\nset_option Elab.async false\n\n" + "\n".join(lines).rstrip("\n") + "\n\n" + after.lstrip("\n"))


if __name__ == '__main__':
    generate()
