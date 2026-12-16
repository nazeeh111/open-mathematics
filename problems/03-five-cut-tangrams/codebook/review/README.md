# Separate checks of the codebook (by the author)

Run the separate checker (by the author) from the `codebook` directory.

```sh
clang++ -O3 -std=c++17 -Wall -Wextra -Werror review/verify.cpp -o /tmp/tangram-review
/tmp/tangram-review candidate.txt
/tmp/tangram-review source17.txt
/tmp/tangram-review --word 0102032123031213010203212303121
```

The eleven-word codebook passes 110 ordered block pairs at 243,389 parity-even factors through length 180 and 28,160 width-19 windows. The seventeen-word codebook passes 272 ordered block pairs at 601,767 parity-even factors and 69,632 width-19 windows. The standalone length-31 sharpness example passes all 16 parity-even factors.

The pairing check scans left to right. At each boundary, it either closes a pair by matching a previously opened substring or opens a pair by choosing the length of its first substring. The previously uncovered text must have enough space to close every open pair. The remaining pairs each have length at most the longest disjoint repeated substring of the whole factor. Parity removes candidates in which some alphabet letter occurs an odd number of times. These conditions preserve every valid pairing.

The window check sorts all windows by text across ordered distinct adjacent blocks. Each group with equal text must have a common start phase modulo 256. For phases 0 through 249, it also tests common identity of the first block. For phases 250 through 255, it tests common identity of the second block.

Run the negative controls from the same directory.

```sh
python3 - <<'PY'
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

words = Path('candidate.txt').read_text().splitlines()
square = [words[0][0] * 2 + words[0][2:], *words[1:]]
shift = [words[0], words[0][1:] + words[0][0], *words[2:]]
with TemporaryDirectory(dir='review') as directory:
    for label, fixture, options in [('square', square, []),
                                    ('shift', shift, ['--windows-only'])]:
        path = Path(directory) / (label + '.txt')
        path.write_text('\n'.join(fixture) + '\n')
        result = run(['/tmp/tangram-review', str(path), *options], check=False)
        assert result.returncode == 1, label
PY
```

Both commands using mutated fixtures must exit with status 1. The first reports the factor `00` and the second reports a width-19 window with two different phases.
