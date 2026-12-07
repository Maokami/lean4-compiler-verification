#!/bin/sh
set -eu
cd "$(dirname "$0")/../pilot"
lake build
lake env lean Chapter01/Start.lean
lake env lean Chapter02/Start.lean
lake env lean Chapter03/Start.lean
lake env lean Chapter04/Start.lean
lake env lean Chapter05/Start.lean
lake env lean Chapter06/Start.lean
python3 ../tests/lean/check_failure.py
