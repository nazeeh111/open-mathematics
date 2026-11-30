#!/bin/sh
# Quick proof certificates. Long enumerations have their own replay commands.
set -eu
cd "$(dirname "$0")"
check_python=${PYTHON:-python3}
"$check_python" topological/check.py
"$check_python" upper/check.py
"$check_python" census/move_check.py
"$check_python" caps/lift_tau.py
"$check_python" lean/lift_data.py
"$check_python" cover/check_mutant_filling.py
"$check_python" concordance/replay.py
"$check_python" concordance/ribbon_minimal.py
"$check_python" surgery/diagram.py
"$check_python" surgery/torsion.py
"$check_python" surgery/graph_torsion.py
"$check_python" surgery/irreducible.py
"$check_python" torsion_candidates/check.py
mkdir -p .work/lean
cd lean
run_lean() {
    if command -v lean >/dev/null 2>&1; then
        lean "$@"
    else
        nstack-extra lean "$@"
    fi
}
export LEAN_PATH=../.work/lean
for module in VisibleCut Alexander Ribbon CapOrder LiftData LiftFiltration; do
    run_lean -DwarningAsError=true -o "../.work/lean/$module.olean" "$module.lean"
done
run_lean -DwarningAsError=true Check.lean
