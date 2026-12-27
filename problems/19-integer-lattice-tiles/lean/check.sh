#!/bin/sh
# Rebuild all theorem inputs in a new directory and replay the proofs.
set -eu
cd "$(dirname "$0")"
mkdir -p .lake
exec lake env python3 -B verify.py
