"""Replay the ordinary finite local models used by the hypercentral certificate."""
import argparse
import subprocess
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gap', default='gap')
    args = parser.parse_args()
    checks = {
        'commuting_path.g': 'Size(perm)=512 and Length(table[1])=512 and NilpotencyClassOfGroup(perm)=3',
        'matching_admissibility.g': 'Size(G4MatchQ)=2^18 and NilpotencyClassOfGroup(G4MatchQ)=5',
        'matching_adjacent_admissibility.g': 'Size(G4AdjAdmissibleCandidate)=2^18 and NilpotencyClassOfGroup(G4AdjAdmissibleCandidate)=5',
        'class_two_triple.g': ('Size(cfQ)=2^33 and NilpotencyClassOfGroup(cfQ)=6 and '
                               'IsOne(Iterated(cfMarks{[1,4,3,4,2,3]},Comm)) and '
                               'IsOne(Iterated(cfMarks{[1,4,3,2,4,3]},Comm)) and '
                               'Iterated(cfMarks{[1,4,3,2,3]},Comm)=Iterated(cfMarks{[1,3,4,2,3]},Comm)'),
    }
    for source, condition in checks.items():
        code = (f'Read("{source}");; if not ({condition}) then Error("local check failed"); fi; '
                'Print("LOCAL-CHECK-PASSED\\n"); ForceQuitGap(0);')
        result = subprocess.run([args.gap, '-q', '-b', '-T', '-x', '4096', '-c', code],
                                cwd=Path(__file__).resolve().parent, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if (result.returncode or 'Error,' in result.stdout or 'Syntax error' in result.stdout
                or 'LOCAL-CHECK-PASSED' not in result.stdout.splitlines()):
            raise SystemExit(f'{source}\n{result.stdout}')
        print(f'Passed {source}', flush=True)


if __name__ == '__main__':
    main()
