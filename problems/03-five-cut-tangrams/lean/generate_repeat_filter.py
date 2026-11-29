"""Generate a kernel-checkable phase-bucket dictionary for 12-letter windows."""
from itertools import permutations
from pathlib import Path

DIRECTORY = Path(__file__).resolve().parent
CODEWORDS = DIRECTORY.parent / 'codebook' / 'source17.txt'
WIDTH = 12
BLOCK_SIZE = 256


def as_key(window):
    return int(window, 5)


def balanced_tree(entries, indent, leaf):
    if len(entries) == 1:
        return ' ' * indent + leaf(entries[0][1]) + '\n'
    middle = len(entries) // 2
    pivot = entries[middle][0]
    return (
        ' ' * indent + f'if key < {pivot} then\n'
        + balanced_tree(entries[:middle], indent + 2, leaf)
        + ' ' * indent + 'else\n'
        + balanced_tree(entries[middle:], indent + 2, leaf)
    )


def generate():
    words = CODEWORDS.read_text().splitlines()
    n = len(words)
    assert n == 17 and all(len(word) == BLOCK_SIZE for word in words)
    labels = {}
    for first, second in permutations(words, 2):
        joined = first + second
        for offset in range(BLOCK_SIZE):
            key = as_key(joined[offset:offset + WIDTH])
            bucket = (offset + 1) // 2
            assert labels.setdefault(key, bucket) == bucket

    text = [
        'import RepeatFilter\nimport Window17Data\n',
        'namespace Tangrams.RepeatFilter17\nopen Tangrams\n',
    ]
    groups = []
    entries = sorted(labels.items())
    for start in range(0, len(entries), 100):
        group = entries[start:start + 100]
        name = f'bucket{len(groups)}'
        groups.append((group[0][0], name))
        text += [f'private def {name} (key : Nat) : Nat :=\n',
                 balanced_tree(group, 2, str), '\n']
    text += ['def decode (key : Nat) : Nat :=\n',
             balanced_tree(groups, 2, lambda name: name + ' key'), '\n']

    text.append('''
private abbrev code := ConcreteWindow17.code

private def interior (a : Fin 17) : Bool :=
  (List.range 245).all fun p =>
    decode (RepeatFilter.phaseKey code a a p) == (p + 1) / 2

private def seam (a b : Fin 17) : Bool :=
  (List.range' 245 11).all fun p =>
    decode (RepeatFilter.phaseKey code a b p) == (p + 1) / 2

set_option maxHeartbeats 0
set_option maxRecDepth 32768

''')
    for a in range(n):
        text.append(
            f'private theorem interior{a} : interior {a} = true := by decide +kernel\n'
            f'private theorem seam{a} : ∀ b : Fin 17, ({a} : Fin 17) ≠ b → seam {a} b = true :=\n'
            '  by decide +kernel\n'
        )

    for name, statement, dispatch in [
        ('interior', 'interior a = true', lambda i: f'interior{i}'),
        ('seam', 'a ≠ b → seam a b = true', lambda i: f'seam{i} b'),
    ]:
        header = '(a : Fin 17)' if name == 'interior' else '(a b : Fin 17)'
        text.append(f'\nprivate theorem {name}_checked {header} : {statement} := by\n')
        disjunction = ' ∨ '.join(f'a.val = {i}' for i in range(n))
        branches = ' | '.join(f'h{i}' for i in range(n))
        text.append(f'  have range : {disjunction} := by omega\n')
        text.append(f'  rcases range with {branches}\n')
        for i in range(n):
            text.append(f'  · exact (show a = {i} from Fin.ext h{i}).symm ▸ {dispatch(i)}\n')

    text.append('''
theorem phase_buckets : RepeatFilter.PhaseBuckets code decode := by
  intro a b unequal phase bound
  by_cases inside : phase < 245
  · have same : RepeatFilter.phaseKey code a b phase =
      RepeatFilter.phaseKey code a a phase := by
      apply RepeatFilter.phaseKey_eq
      intro j hj
      simp [Upper.ReadWindow, show phase + j < 256 by omega]
    rw [same]
    exact beq_iff_eq.mp (List.all_eq_true.mp (interior_checked a) phase
      (List.mem_range.mpr inside))
  · exact beq_iff_eq.mp (List.all_eq_true.mp (seam_checked a b unequal) phase
      (List.mem_range'.mpr ⟨phase - 245, by omega, by omega⟩))

theorem local_from_short
    (short : ∀ a b : Fin 17, a ≠ b → ∀ phase length : Nat, phase < 256 → 0 < length →
      length ≤ 110 → ¬ Upper.PairedFactor (Upper.ReadWindow code a b phase) 0 length) :
    Upper.LocalAvoidanceAt 19 code :=
  RepeatFilter.reduce_source17_cutoff phase_buckets short

#print axioms phase_buckets
#print axioms local_from_short
end Tangrams.RepeatFilter17
''')
    (DIRECTORY / 'Repeat17.lean').write_text(''.join(text))


if __name__ == '__main__':
    generate()
