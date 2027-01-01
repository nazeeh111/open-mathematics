"""Check the literal product codes of the joint multitape problem.

Use independent enumeration for the label positions. Delimit the width
and each label exactly as encMap does. Include every string of length
at most 13 for two rows, whether or not it is the image of an instance.
"""
from itertools import product
from pathlib import Path
import subprocess

from compare_formats import convert
from cubic import accepts


ROOT = Path(__file__).resolve().parents[2]


def delimit(word):
    return ''.join('1'+b for b in word) + '0'


def encode(n, grouped):
    return delimit('1'*n) + ''.join(map(delimit, grouped))


def tests():
    words = {}
    for h, top in [(1, 4), (2, 5), (3, 3), (4, 2)]:
        for n in range(1, top+1):
            for assignment in product('01', repeat=(2*h-1)*n-h):
                raw = ''.join(assignment)
                z = encode(n, convert(h, n, raw))
                yield f'pack {h} {raw or "empty"}', z
                yield f'unpack {h} {z}', raw or 'empty'
                if h == 2:
                    words[z] = raw
                    yield f'decide {z}', 'fold' if accepts(raw) else 'no fold'
    if len(words) != 9362:
        raise ValueError('collision or incomplete census')

    for k in range(14):
        for bits in product('01', repeat=k):
            z = ''.join(bits)
            yield f'unpack 2 {z or "empty"}', words.get(z,'invalid')
            answer = 'fold' if z in words and accepts(words[z]) else 'no fold'
            yield f'decide {z or "empty"}', answer

    # One full-size valid map. Every header bit and tag is checked.
    # A data flip yields the map with just that crease inverted.
    raw = '1110101111010'
    z = encode(5, convert(2, 5, raw))
    for j in range(len(z)):
        bad = z[:j] + ('1' if z[j]=='0' else '0') + z[j+1:]
        yield 'unpack 2 '+bad, words.get(bad,'invalid')
        answer = 'fold' if bad in words and accepts(words[bad]) else 'no fold'
        yield 'decide '+bad, answer

    for q in ['pack 0 0','pack 2 empty','unpack 0 110','unpack 1 0','decide x']:
        yield q,'invalid'


def main():
    cases = list(tests())
    data = ''.join(q+'\n' for q,_ in cases)
    out = subprocess.run(['lean','-j1','-s','131072','-DwarningAsError=true',
                          '--run',str(ROOT/'lean'/'FormatCLI.lean')],
                         input=data,text=True,stdout=subprocess.PIPE,check=True)
    for (q, expected), actual in zip(cases, out.stdout.splitlines(), strict=True):
        if expected != actual:
            raise ValueError((q,expected,actual))
    print(f'Checked {len(cases)} framed commands, including all 16383 short strings.')


if __name__ == '__main__':
    main()
