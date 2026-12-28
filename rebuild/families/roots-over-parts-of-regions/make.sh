#!/bin/bash
# bash make.sh MODULE OUT          the Lean text of MODULE at OUT/<path>.lean
# bash make.sh --all OUT [LANES]   all texts of the tables, on LANES processors (8)
# bash make.sh --sums OUT [LANES]  the same without writing the texts: OUT/sums.tsv with the SHA-256 of each
# Needs python3 (standard library), zstd and, for the first call, g++ with quadmath: it compiles program/facecert.cpp once, into a folder of the temporary directory (TMPDIR), never into this folder.
# FACECERT=... names a program that is compiled already.
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd); export PYTHONDONTWRITEBYTECODE=1
if [ -z "${FACECERT:-}" ]; then
  T=${TMPDIR:-/tmp}; B=$T/roots-over-parts-of-regions.$(id -u).$(sha256sum < "$H/program/facecert.cpp" | cut -c1-16)
  if [ ! -d "$B" ]; then      # compiled apart, put in place in one step: calls may run side by side
    C=$(mktemp -d "$T/compile.XXXXXX") && g++ -O3 -std=c++17 -ffp-contract=off -o "$C/facecert" "$H/program/facecert.cpp" -lquadmath || { echo "program/facecert.cpp was not compiled" >&2; [ -z "$C" ] || rm -r "$C"; exit 1; }
    mv -T "$C" "$B" 2>/dev/null || rm -r "$C"
  fi
  [ -O "$B" ] && [ -x "$B/facecert" ] || { echo "$B is not a folder of this user with the compiled program: remove it, or name a compiled program in FACECERT" >&2; exit 1; }
  FACECERT=$B/facecert
fi
export FACECERT
if [ "$1" = --all ] || [ "$1" = --sums ]; then python3 "$H/program/regions.py" "$1" "$O" "${3:-8}"; else python3 "$H/program/regions.py" "$1" "$O"; fi
