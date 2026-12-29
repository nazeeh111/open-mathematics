"""Negative controls for check.py. All mutations happen in memory."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch

import check


def reject(label, test):
    try:
        with redirect_stdout(StringIO()):
            test()
    except AssertionError:
        print('Rejected', label)
    else:
        raise AssertionError('Undetected mutation: ' + label)


def change_file(name, before, after):
    def edited(path, *args, **kwargs):
        content = read(path, *args, **kwargs)
        if path.name == name:
            if before not in content:
                raise ValueError(before)
            content = content.replace(before, after, 1)
        return content
    return patch.object(Path, 'read_text', edited)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run Python with assertions enabled')
    read = Path.read_text
    with redirect_stdout(StringIO()):
        check.check_input(None)
        extra = check.check_dual()
        check.check_probes(extra)
        check.check_deletions()
    with change_file('EightPoints.lean', '(2,2,-1)', '(2,2,1)'):
        reject('a sign change in the input coordinates', lambda: check.check_input(None))
    with change_file('EightPoints.lean', '((0,1,2),(1,2,4))', '((0,1,2),(1,3,5))'):
        reject('a changed pairing', lambda: check.check_input(None))
    with change_file('EightObstruction.lean', '((1,2,3),-1)', '((1,2,3),1)'):
        reject('an internal dual sign change preserving the objective', check.check_dual)
    with change_file('EightPacking.lean', '(5,9,5,1)', '(5,8,5,1)'):
        reject('a wrong positive barycentric coefficient', lambda: check.check_probes(extra))
    with change_file('EightTests.lean', '[B,j 1,A,j 2', '[B,j 2,A,j 1'):
        reject('a deletion order with the right labels and a false step', check.check_deletions)
    with change_file('EightCrossing.lean', '[B,j 1,j 0,A', '[B,j 0,j 1,A'):
        reject('a full order with the right labels and a false step', check.check_deletions)
    for cell in [(0, 1, 2, 3), (0, 1, 2, 4)]:
        assert min(check.numerators((11, 7, -1, 4), cell)) > 0
    assert not check.separate((0, 1, 2, 3), (0, 1, 2, 4))
    print('Rejected a same-side pair with overlapping interiors.')
