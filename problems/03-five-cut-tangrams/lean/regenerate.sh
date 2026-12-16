#!/bin/sh
# Regenerate the proposed proof data. The emitted declarations are intended for Lean checking.
set -eu
cd "$(dirname "$0")"
mkdir -p build/boxes
python3 generate_witnesses.py
python3 generate_tree.py
python3 generate_windows.py
python3 generate_windows.py --source17
python3 generate_range_cover.py
python3 generate_repeat_filter.py
python3 generate_mask_index.py
c++ -std=c++17 -O3 certificates/generate_residuals.cpp -o build/make-residuals
build/make-residuals ../codebook/source17.txt > build/residuals.tsv
cmp build/residuals.tsv certificates/residuals.tsv
python3 generate_residual_dispatch.py
python3 generate_weight_proof.py
c++ -std=c++17 -O3 certificates/boxes.cpp -o build/make-boxes
build/make-boxes ../codebook/source17.txt build/boxes
python3 generate_box_rows.py build/boxes
