#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build Philosophy Tests --wfail
lake env lean -DwarningAsError=true Tools/Inventory.lean
lake env lean -DwarningAsError=true Tools/FindReuse.lean
python3 -m unittest discover -s Tools
python3 Tools/catalog.py
python3 Tools/replay.py
