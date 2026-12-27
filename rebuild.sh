#!/usr/bin/env bash
# All dependencies are preinstalled. See README.md for the two cache paths.
set -euo pipefail
cd "$(dirname "$0")"
ulimit -v 7340032
mkdir -p .work
exec 8>.work/rebuild.lock
flock 8
tex=${TECTONIC:-tectonic}
command -v "$tex" >/dev/null || { echo "Set TECTONIC to the compiler path." >&2; exit 1; }
packages=${LEAN_PACKAGES:-lean/.lake/packages}
[[ -d "$packages" ]] || { echo "Set LEAN_PACKAGES to the precompiled package directory." >&2; exit 1; }
LEAN_PACKAGES=$(cd "$packages" && pwd)
export LEAN_PACKAGES
(
    cd lean
    pin=$(<lean-toolchain)
    version=$(nice -n 15 lean --version)
    echo "$version"
    [[ "$version" == *"version ${pin##*:v},"* ]] ||
        { echo "Use the pinned lean-toolchain." >&2; exit 1; }
)
# Rebuild missing outputs, and flag differences from any supplied data.
check_data() {
    if [[ -e "$1" ]]; then
        cmp "$1" ".work/$1"
    else
        cp ".work/$1" "$1"
    fi
}
nice -n 15 cc -std=c99 -O3 -Wall -Wextra -Werror simulate.c -o .work/simulate
nice -n 15 .work/simulate > .work/measurements.csv
check_data measurements.csv
nice -n 15 python3 -B measure.py > .work/measurements.tex
check_data measurements.tex
nice -n 15 python3 -B verify.py
nice -n 15 python3 -B check_sharp.py
nice -n 15 "$tex" -X compile paper.tex
test -s paper.pdf
bash lean/build.sh | tee .work/lean.log
(
    cd lean
    source env.sh
    nice -n 15 lean -j1 -s16384 -M6000 -DElab.async=false -DwarningAsError=true tests/Problem.lean
)
echo 'All checks passed.'
