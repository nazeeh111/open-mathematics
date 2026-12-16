"""Reject any axiom outside the standard Lean logical basis in the audit."""

from pathlib import Path
import re
import sys


def main():
    script, transcript = (Path(name).read_text(encoding='utf-8') for name in sys.argv[1:])
    checks = re.findall(r'^#print axioms ([.\w]+)$', script, re.M)
    seen = re.findall(r"'([^']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                      transcript)
    actual = {name.removeprefix('ThreeRows.') for name, _ in seen}
    if not checks or len(checks) != len(seen) or actual != set(checks):
        raise ValueError('incomplete audit transcript')
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    used = {item.strip() for _, values in seen for item in values.split(',') if item.strip()}
    if used - allowed:
        raise ValueError(f'unexpected axioms {used - allowed}')
    print('Checked', len(seen), 'axiom lists. Combined dependencies:', ', '.join(sorted(used)))


if __name__ == '__main__':
    main()
