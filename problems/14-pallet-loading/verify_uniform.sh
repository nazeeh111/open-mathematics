#!/bin/sh
# Run in this directory beside cyclic.py.
# The default suite uses short examples. Extended checks can take hours.
set -eu
cd "$(dirname "$0")"
if [ "$#" -gt 1 ]; then
    echo 'Usage: sh verify_uniform.sh [--extended]' >&2
    exit 2
fi
case ${1-} in
    ''|--extended) ;;
    *) echo 'Usage: sh verify_uniform.sh [--extended]' >&2; exit 2 ;;
esac
# The checks make use of Python assertions. Keep them on throughout.
unset PYTHONOPTIMIZE
python3 -B test_uniform_walls.py
python3 -B audit_banks.py
python3 -B audit_lattice.py
python3 -B audit_enlarged.py
python3 -B audit_boxes.py
python3 -B audit_pumping.py Audit.test_shared_ends Audit.test_uniform
if [ "${1-}" = --extended ]; then
    python3 -B audit_pumping.py Audit.test_programs Audit.test_large Audit.test_corner Audit.test_collections
    python3 -B audit_quick.py
    python3 -B audit_complete.py
    python3 -B audit_scales.py
    python3 -B audit_pumping.py Audit.test_physical
fi
