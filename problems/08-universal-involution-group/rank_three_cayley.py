"""Export a proof-producing upper table for the three-involution universal group."""
from dataclasses import dataclass
from itertools import combinations, product
from pathlib import Path

from first_residual_module import Group


def reduce_word(word):
    stack = []
    for letter in word:
        if stack and stack[-1] == letter:
            stack.pop()
        else:
            stack.append(letter)
    return tuple(stack)


def cyclic_forms(word):
    """For each rotation/inverse return the conjugator from the original word."""
    for reverse in (False, True):
        core = reduce_word(word[::-1] if reverse else word)
        prefix = ()
        while len(core) > 1 and core[0] == core[-1]:
            prefix += core[:1]
            core = core[1:-1]
        for i in range(len(core)):
            yield core[i:] + core[:i], reverse, reduce_word(prefix + core[:i])


def letters(word):
    return '[' + ','.join(map(str, word)) + ']'


@dataclass(frozen=True)
class Expression:
    word: tuple
    lean: str


def make_relators():
    witnesses = {}

    def insert(expr):
        key = reduce_word(expr.word)
        if key and (key not in witnesses or len(expr.word) < len(witnesses[key].word)):
            witnesses[key] = expr

    for i in range(3):
        insert(Expression((i,), f'(.mark {i})'))
        for size in (1, 2):
            for h in product(range(3), repeat=size):
                insert(Expression(h[::-1] + (i,) + h, f'(.conj (.mark {i}) {letters(h)})'))
    for x, y in combinations(list(witnesses.values()), 2):
        word = (x.word + y.word) * 2
        if len(reduce_word(word)) <= 10:
            insert(Expression(word, f'(.comm {x.lean} {y.lean})'))
    seeds = [Expression(x.word * 2, f'(.square {x.lean})') for x in witnesses.values()]
    seeds += [Expression((x.word + y.word) * 4, f'(.fourth {x.lean} {y.lean})')
              for x, y in combinations(witnesses.values(), 2)]
    templates = {}
    relators = set()
    for seed in sorted(seeds, key=lambda s: (len(s.word), s.lean)):
        forms = list(cyclic_forms(seed.word))
        if not forms or len(forms[0][0]) > 24:
            continue
        relators.add(min(form[0] for form in forms))
        for word, reverse, by_word in forms:
            templates.setdefault(word, (seed, reverse, by_word))
    return sorted(relators, key=lambda w: (len(w), w)), templates


def certificate(group, relators):
    size = len(group.words)
    edge = [[3 * min(u, group.right_marks[s][u]) + s for s in range(3)] for u in range(size)]
    missing = {e for row in edge for e in row}
    for u, word in enumerate(group.words):
        if word:
            missing.remove(edge[u][word[-1]])
    initial = len(missing)
    height = [0] * (3 * size)
    loops = {}
    for limit in sorted(set(map(len, relators))):
        previous = -1
        while missing and len(missing) != previous:
            previous = len(missing)
            for word in relators:
                if len(word) > limit:
                    break
                for start in range(size):
                    u = start
                    hole = None
                    max_height = 0
                    for j, s in enumerate(word):
                        e = edge[u][s]
                        if e in missing:
                            if hole is not None:
                                break
                            hole = (e, j, u, s)
                        else:
                            max_height = max(max_height, height[e])
                        u = group.right_marks[s][u]
                    else:
                        assert u == start
                        if hole is not None:
                            e, j, src, s = hole
                            lhs = word[j:] + word[:j]
                            loops[3 * src + s] = lhs
                            loops[3 * group.right_marks[s][src] + s] = (s,) + lhs[:0:-1]
                            height[e] = max_height + 1
                            missing.remove(e)
        if not missing:
            break
    if missing:
        raise ValueError(f'{len(missing)} unoriented edges remain unproved')
    assert len(loops) == 2 * initial
    return loops, [height[e] for row in edge for e in row]


def packed(name, width, values):
    """Store fixed-width entries in a literal for kernel shift-and-mask reduction."""
    values = list(values)
    assert all(0 <= v < 2**width for v in values)
    bits = sum(v << (i * width) for i, v in enumerate(values))
    return (f'private def {name}Bits : Nat := 0x{bits:x}\n'
            f'def {name} (i : Nat) : Nat := ({name}Bits >>> ({width} * i)) % {2**width}\n')



def main():
    group = Group()
    relators, templates = make_relators()
    loops, heights = certificate(group, relators)
    used = sorted(set(loops.values()))
    numbers = {w: i + 1 for i, w in enumerate(used)}
    rules = []
    for w in used:
        seed, rev, conj = templates[w]
        assert reduce_word(w) == reduce_word(conj[::-1] + (seed.word[::-1] if rev else seed.word) + conj)
        rules.append(f'  ⟨{w[0]}, {letters(w[1:])}, {seed.lean}, {str(rev).lower()}, {letters(conj)}, by decide⟩')
    data = [
        'import CayleyRelators\n\n-- Generated by rank_three_cayley.py.\nnamespace UniversalInvolutionGroup.RankThreeData\nopen CayleyRelators\nset_option maxRecDepth 16384\n',
        '''structure Loop where
  first : Fin 3
  tail : List (Fin 3)
  seed : Seed 3
  backwards : Bool
  conjugator : List (Fin 3)
  valid : red (first :: tail) = red (conjugated seed backwards conjugator)
''',
        'def loops : Array Loop := #[\n' + ',\n'.join(rules) + '\n]\n',
        packed('wordCode', 32, [sum((v+1) << (2*i) for i,v in enumerate(word)) for word in group.words]),
        """private def unpackWord : Nat → Nat → List (Fin 3)
  | 0, _ => []
  | fuel+1, code =>
    if code = 0 then [] else ⟨((code % 4) - 1) % 3, Nat.mod_lt _ (by decide)⟩ :: unpackWord fuel (code / 4)
def representatives (i : Nat) := unpackWord 16 (wordCode i)
""",
        packed('neighbors', 11, (group.right_marks[s][u] for u in range(2048) for s in range(3))),
        packed('heights', 4, heights),
        packed('justifications', 6, [numbers[loops[i]] if i in loops else 0 for i in range(6144)]),
        'end UniversalInvolutionGroup.RankThreeData\n'
    ]
    out = Path(__file__).with_name('lean') / 'RankThreeData.lean'
    left_data = Path(__file__).with_name('lean') / 'RankThreeLowerData.lean'
    labels = [sum((word.count(s) % 2) << s for s in range(3)) for word in group.words]
    left_data.write_text('import Std\n\n-- Generated by rank_three_cayley.py.\n'
                         'namespace UniversalInvolutionGroup.RankThreeLowerData\n' +
                         packed('leftNeighbors', 11, (group.left_marks[s][u]
                                for u in range(2048) for s in range(3))) +
                         packed('parities', 3, labels) +
                         'end UniversalInvolutionGroup.RankThreeLowerData\n')
    out.write_text('\n'.join(data))
    print(f'{len(loops)//2} inferred edges, {len(used)} relator templates, maximum height {max(heights)}')


if __name__ == '__main__':
    main()
