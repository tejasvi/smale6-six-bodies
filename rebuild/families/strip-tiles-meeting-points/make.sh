#!/bin/bash
# bash make.sh MODULE OUT [MODULE ..]   writes the Lean text of MODULE (and of the others) into the folder OUT (for MMA_<tile>_S<k> and MMA_<tile>_T all tree files of the tile; MODULE may also be the name of a tile: all its files).
# The C parts are built once into the folder STRIP_BUILD-<sum of the sources> (default: in the place for temporary files). PYTHON = the Python with numpy, CC = the C compiler.
set -eu
D="$(cd "$(dirname "$0")" && pwd)"; mkdir -p "$2"; export PYTHON="${PYTHON:-python3}"; H="$(cat "$D"/program/fast/*/* "$D"/program/engine/*.py | sha256sum | cut -c1-12)"; B="${STRIP_BUILD:-${TMPDIR:-/tmp}/strip-tiles-build-$(id -u)}-$H"
if [ ! -e "$B/fast/build.sh" ]; then N="$(mktemp -d "$B.XXXXXX")"; cp -r "$D/program/fast" "$N/fast"; bash "$N/fast/build.sh" || { echo "the C parts of program/fast could not be built (they need a C compiler and the headers of Python: python3-dev, python3-devel); without them the last digits differ" >&2; exit 3; }; mv -T "$N" "$B" 2>/dev/null || { [ -e "$B/fast/build.sh" ] && rm -r "$N"; }; fi
WORK="$(mktemp -d)"; trap 'rm -r "$WORK"' EXIT
export WORK OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=1024 NPY_DISABLE_CPU_FEATURES="X86_V4 AVX512_ICL AVX512_SPR" FASTPTM=2 FASTNEWTON_CHECK=0 MODEL_PRODUCT="$B" PYTHONPATH="$B/fast/autoload${PYTHONPATH:+:$PYTHONPATH}"
# hypot, abs and the square root of complex numbers end in another digit now and then where the C library is built for processors with fused multiply-add, whatever its version. One number shows it; then the plain steps are laid in front of Python, and the number is asked once more.
digit() { "$PYTHON" -I -c 'print(abs(17+27j).hex())'; }; OURS=0x1.fe7f6f939a554p+4; X=; if [ "$(digit)" != $OURS ]; then X="$B/same_digits_241.so"
  [ -s "$X" ] || { "${CC:-gcc}" -O2 -march=x86-64 -mtune=generic -ffp-contract=off -fPIC -shared -o "$X.$$" "$D/program/same_digits_241.c" -lm && mv "$X.$$" "$X"; } || { echo "program/same_digits_241.c could not be built; with this C library some last digits would differ" >&2; exit 3; }
  [ "$(export LD_PRELOAD="$X"; digit)" = $OURS ] || { echo "$X does not reach this Python (a space in its path?); some last digits would differ" >&2; exit 3; }; fi
env ${X:+LD_PRELOAD="$X"} "$PYTHON" -s "$D/program/make_tile.py" "$D/program" "$D/data" "$2" "$1" "${@:3}" 2> "$WORK/messages" || { grep -v '^fast' "$WORK/messages" >&2; exit 1; }
