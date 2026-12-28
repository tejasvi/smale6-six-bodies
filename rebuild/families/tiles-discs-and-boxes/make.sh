#!/bin/bash
# bash make.sh MODULE OUT [MODULE ..]   writes the Lean text of MODULE (and of the others) into the folder OUT. MODULE may also be the name of a tile: all its files. The files of one call belong to tiles of one form of the planner (data/editions.tsv); one tile a call is always right.
# The C parts are built once into the folder TILE_BUILD-<sum of the sources> (default: in the place for temporary files). PYTHON = the Python with numpy, CC = the C compiler.
set -eu
D="$(cd "$(dirname "$0")" && pwd)"; mkdir -p "$2"; export PYTHON="${PYTHON:-python3}"
V="$("$PYTHON" -s -c "import numpy, mpmath; print(numpy.__version__)" 2>/dev/null)" || { echo "$PYTHON has no numpy or no mpmath; both are needed (README.md)" >&2; exit 3; }
H="$(cat "$D"/program/fast/*/* "$D"/program/engine/*.py | sha256sum | cut -c1-12)"; B="${TILE_BUILD:-${TMPDIR:-/tmp}/tile-build-$(id -u)}-$H"
if [ ! -e "$B/fast/build.sh" ]; then N="$(mktemp -d "$B.XXXXXX")"; cp -r "$D/program/fast" "$N/fast"; bash "$N/fast/build.sh" || { echo "the C parts of program/fast could not be built; without them the last digits differ" >&2; exit 3; }; mv -T "$N" "$B" 2>/dev/null || [ -e "$B/fast/build.sh" ]; fi
export WORK="$(mktemp -d)" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE="${OPENBLAS_L2_SIZE:-1024}" NPY_DISABLE_CPU_FEATURES="X86_V4 AVX512_ICL AVX512_SPR" FASTPTM=2 FASTNEWTON_CHECK=0 PYTHONPATH="$B/fast/autoload${PYTHONPATH:+:$PYTHONPATH}"
"$PYTHON" -s "$D/program/make_tile.py" "$D/program" "$D/data" "$2" "$1" "${@:3}" 2> "$WORK/messages" || { cat "$WORK/messages" >&2; exit 1; }
case "$V" in 2.5.*) ;; *) echo "written with numpy $V; the published sums belong to numpy 2.5, the last digits may be others" >&2; exit 3;; esac
