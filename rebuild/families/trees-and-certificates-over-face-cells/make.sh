#!/bin/bash
# make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean
# make.sh -l LIST OUT     the modules of a list, one a line        make.sh -p PART.. OUT     all modules of these parts of the table (0 .. 255; 7:0/20 = first of twenty pieces of part 7)
# Needs: python 3.11 or newer with numpy 2.5.3, sympy 1.14.0, mpmath 1.3.0; gcc and g++ for x86-64 with GMP and libquadmath; zstd.  PYTHON names another python.
# Three helper programs and a small library are compiled once, into a folder of the temporary directory (TMPDIR), never into this folder; BUILD names a folder where they are compiled already.
set -e
H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
[ $# -ge 2 ] || { sed -n '2,5p' "$H/make.sh"; exit 2; }
OUT="${@: -1}"
if [ -z "${BUILD:-}" ]; then
  T=${TMPDIR:-/tmp}; S=$H/program; BUILD=$T/trees-and-certificates-over-face-cells.$(id -u).$(cat "$S/zero.cpp" "$S/facecert.cpp" "$S/radius_helper.c" "$S/linear.c" | sha256sum | cut -c1-16)
  if [ ! -d "$BUILD" ]; then      # compiled apart, put in place in one step: calls may run side by side
    C=$(mktemp -d "$T/compile.XXXXXX") && g++ -O2 -std=c++17 -ffp-contract=off -o "$C/zero" "$S/zero.cpp" -lquadmath && g++ -O2 -std=c++17 -ffp-contract=off -o "$C/facecert" "$S/facecert.cpp" -lquadmath &&
      gcc -O2 -o "$C/radius_helper" "$S/radius_helper.c" -lgmp && gcc -O2 -ffp-contract=off -shared -fPIC -o "$C/linear.so" "$S/linear.c" -lm || { echo "the helper programs were not compiled" >&2; [ -z "$C" ] || rm -r "$C"; exit 1; }
    mv -T "$C" "$BUILD" 2>/dev/null || rm -r "$C"
  fi
  [ -O "$BUILD" ] || { echo "$BUILD belongs to another user: name a folder in BUILD" >&2; exit 1; }
fi
export BUILD
"${PYTHON:-python3}" -B "$H/program/make.py" "$OUT" "${@:1:$#-1}"
