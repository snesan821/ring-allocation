#!/usr/bin/env bash
set -euo pipefail
ulimit -v 7340032
packages=${LEAN_PACKAGES:-.lake/packages}
[[ -d "$packages" ]] || { echo 'Missing package directory. See README.md.' >&2; exit 1; }
packages=$(cd "$packages" && pwd)
export LEAN_NUM_THREADS=1
# Leave address space for the mapped imports when leanchecker reserves a heap arena.
export MIMALLOC_ARENA_RESERVE=128MiB
mkdir -p .build
exec 9>.build/serial.lock
flock 9
export LEAN_PATH="$PWD/.build"
for d in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$d"
done
test -f "$packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Fin/Basic.olean"
python3 - "$packages" <<'PY'
import json, subprocess, sys
from pathlib import Path
for package in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    path = Path(sys.argv[1]) / package["name"]
    rev = subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],text=True).strip()
    if rev != package["rev"]:
        sys.exit("Dependency differs from the manifest at " + str(path))
PY
