#!/bin/bash
# bash make.sh MODULE OUT    the text of MODULE (MmInt1.EndData_<tag>) then stands at OUT/MmInt1/EndData_<tag>.lean
# PYTHON=<program>           a Python with numpy 2.5.5 and mpmath (else python3)
# NEWTON_LIB=<file>          program/newton.c compiled already (else it is compiled for this call)
set -eu
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
case "$1" in
  MmInt1.EndData_m24m13_1_c0|MmInt1.EndData_m24m13_1_c0_*)      # one cell in an older form, fourteen texts, stored
    f="${1//.//}.lean"; mkdir -p "$2"; [ -s "$2/$f" ] || zstd -dcq --long=27 "$HERE/data/one_cell_as_texts.tar.zst" | tar -xf - -C "$2" "$f"; exit 0 ;;
esac
if [ -z "${NEWTON_LIB:-}" ]; then
  D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
  cc -O3 -ffp-contract=off -shared -fPIC -o "$D/newton.so" "$HERE/program/newton.c" -lm
  export NEWTON_LIB="$D/newton.so"
fi
"${PYTHON:-python3}" -B "$HERE/program/make_cells.py" "$HERE/data" "$1" "$2"
