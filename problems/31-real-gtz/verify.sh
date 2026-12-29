#!/bin/sh
# Build the public theorem from the archived integer tree.
set -eu
cd "$(dirname "$0")"
python3 exchange.py
python3 certificate/audit.py
python3 certificate/test.py
python3 certificate/emit.py --check
cd lean
lake build GTZ.Theorem Replay
lake env lean -DwarningAsError=true Controls.lean
lake env lean -DwarningAsError=true CertificateControls.lean
lake env lean -DwarningAsError=true Acceptance.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Exchange.lean
