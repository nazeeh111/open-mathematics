#!/bin/zsh
# Run with Lean v4.19.0 and Python 3.9 or later, no Lake or other packages.
set -eu
cd "${0:A:h}"
lean="${LEAN:-lean}"
target="${1:-.replay}"
mkdir -p "$target"
export LEAN_PATH="${target:A}"
"$lean" --version | tee "$target/lean-version.log"
grep -q 'version 4.19.0,' "$target/lean-version.log"
proof_names=(ContactBound EightPoints EightObstruction ExteriorGroups EightGluing EightPacking EightTests EightPackingTests EightCrossing)
run_lean() {
  "$lean" --trust=0 -j1 -s 40000 -DwarningAsError=true "$@"
}
for name in "${proof_names[@]}"; do
  printf '%s  %s\n' "$(date -u '+%Y-%m-%d %H:%M:%S UTC')" "$name"
  if ! run_lean -R src "src/$name.lean" -o "$target/$name.olean" > "$target/$name.log" 2>&1; then
    tail -30 "$target/$name.log"
    exit 1
  fi
done
if ! run_lean ImportObstruction.lean > $target/ImportObstruction.log 2>&1; then
  tail -30 $target/ImportObstruction.log
  exit 1
fi
printf '%s  completed separate import\n' "$(date -u '+%Y-%m-%d %H:%M:%S UTC')"
python3 -B - <<'PY'
from pathlib import Path
import re, os

safe = {'propext','Classical.choice','Quot.sound'}
sources = [*sorted(Path('src').glob('*.lean')), Path('ImportObstruction.lean')]
reports = []
for filename in sources:
    src = filename.read_text()
    assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b',src)
    log = (Path(os.environ['LEAN_PATH']) / (filename.stem+'.log')).read_text()
    assert not re.search(r'\b(?:error:|warning:|sorryAx|Lean.ofReduceBool)',log)
    checks = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])",log)
    assert checks and len(checks)==src.count('#print axioms'),filename
    for name, dependencies in checks:
        assert not dependencies or set(dependencies.split(', ')) <= safe
        reports.append((name,dependencies))
assert any(k=='by_incidence' for k,d in reports)
assert any(k=='by_packing' for k,d in reports)
assert any(k=='uncontracted' for k,d in reports)
print(len(sources),'Lean source files.',len(reports),'axiom reports from',len(set(reports)),'distinct declarations.')
print('All dependencies are within',sorted(safe))
PY
