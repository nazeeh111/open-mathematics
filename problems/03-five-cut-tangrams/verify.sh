#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .verify
python3 lower/verify.py
python3 codebook/anchor.py codebook/candidate.txt
c++ -O3 -std=c++17 codebook/local.cpp -o .verify/local
.verify/local codebook/candidate.txt 180
c++ -O3 -std=c++17 codebook/review/verify.cpp -o .verify/review
.verify/review codebook/candidate.txt
.verify/review --word 0102032123031213010203212303121
python3 codebook/anchor.py codebook/source17.txt
.verify/local codebook/source17.txt 180
.verify/review codebook/source17.txt

python3 lean/generate_weight_proof.py --verify-only
