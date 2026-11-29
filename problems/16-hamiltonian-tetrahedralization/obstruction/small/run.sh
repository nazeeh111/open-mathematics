#!/usr/bin/env bash
# From this directory, with the official source archive in .work/.
set -euo pipefail
mkdir -p .work
archive=.work/plantri58.tar.gz
digest=e78a944116fec9f2c9f5e484206276cc2b0043bae803e9815f4b2683614629b8
python3 - "$archive" "$digest" <<'PY'
import hashlib, pathlib, sys
if hashlib.sha256(pathlib.Path(sys.argv[1]).read_bytes()).hexdigest() != sys.argv[2]:
    raise SystemExit("plantri archive digest mismatch")
PY
tar -xzf "$archive" -C .work
cc -O3 .work/plantri58/plantri.c -o .work/plantri
c++ -std=c++17 -O3 -Wall -Wextra -pedantic check.cpp -o .work/check
# Expected counts from the table headed "Convex polytopes" in plantri-guide.txt.
all=(1 2 7 34 257 2606 32300 440564)
core=(1 1 4 14 67 428 3515 31763 307543 3064701)
for i in "${!all[@]}"; do
    n=$((4+i))
    .work/plantri -pc3m3a "$n" | .work/check "$n" 3 "${all[$i]}"
done
for i in "${!core[@]}"; do
    n=$((6+i))
    .work/plantri -pc3m4a "$n" | .work/check "$n" 4 "${core[$i]}"
done
