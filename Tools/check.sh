#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build Philosophy Tests --wfail
lake env lean -DwarningAsError=true Tools/Inventory.lean
python3 Tools/test_catalog.py
python3 Tools/catalog.py
python3 Tools/replay.py
