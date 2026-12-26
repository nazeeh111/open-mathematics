"""Negative controls for the finite reduction, using copies in memory only.

Run from any directory with python3 -I -B. The default uses the recorded
application transcript. A separate Lean run produces that transcript.
"""

from pathlib import Path
from runpy import run_path
from unittest.mock import patch


def rejected(label, pattern, function, *args):
    try:
        function(*args)
    except ValueError as exc:
        if pattern not in str(exc):
            raise
        print("Rejected", label)
        return
    raise AssertionError("accepted " + label)


def controls(root, program, application, reports):
    data = application.read_bytes()
    verify = run_path(str(program))
    names, inspect, inventory = (verify[k] for k in ('names', 'inspect', 'inventory'))
    expected = names(data)
    output = reports.read_text()
    inspect(expected, output)
    inventory(root)
    print("Matched the application, 138 reports and 588 local imports")
    for name in expected[:5]:
        item = b'#print axioms ' + name.encode()
        for kind, value in [('omission', b''), ('substitution', b'#print axioms Prophet58.val')]:
            rejected(kind + " of " + name, "unexpected dependency", names,
                     data.replace(item, value))
    rejected("changed application retaining all names", "application source",
             names, data.replace(b'373891935', b'373891934'))
    for token in ('sorryAx', 'native_decide', 'trustCompiler'):
        rejected(token, "unexpected diagnostic", inspect, expected, output + token)
    rejected("extra axiom", "unexpected axiom", inspect, expected,
             output.replace('propext', 'Unknown.extra', 1))
    rejected("missing report", "report mismatch", inspect, expected,
             output.replace("'" + expected[2] + "'", "'omitted'", 1))
    original = Path.read_bytes
    for module in ['MarginPart3', 'MarginAreas', 'MarginGuard']:
        member = root / 'Prophet58' / (module + '.lean')

        def changed(path):
            data = original(path)
            if path != member:
                return data
            token = {'MarginPart3': b'1526766004095803804',
                     'MarginAreas': b'14215299304812', 'MarginGuard': b'400'}[module]
            i = data.index(token) + len(token) - 1
            return data[:i] + bytes([data[i] ^ 1]) + data[i+1:]

        with patch.object(Path, 'read_bytes', changed):
            rejected("one altered byte in " + module, "project source", inventory, root)

    inventory(root)
    print("Original inventory still matches")


if __name__ == '__main__':
    base = Path(__file__).resolve().parent
    controls(base, base / 'verify_margins.py', base / 'CheckMargins.lean',
             base.parent / 'verified' / 'margins.txt')
