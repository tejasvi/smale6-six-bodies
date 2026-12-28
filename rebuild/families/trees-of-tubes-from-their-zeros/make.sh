#!/bin/bash
# bash make.sh MODULE OUT    writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh --all OUT     writes all 56,674 texts (28 GB)
# bash make.sh --sums        writes nothing, prints one line a text: module TAB SHA-256
# Needs zstd and a C++17 compiler (CXX, default g++). Reads only this folder; the compiled program is kept in program/. THREADS says how many threads work side by side.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
[ -x "$here/program/tubes" ] || { "${CXX:-g++}" -O2 -std=c++17 -ffp-contract=off -pthread -o "$here/program/tubes.$$" "$here/program/tubes.cpp" && mv "$here/program/tubes.$$" "$here/program/tubes"; }
export DATA="$here/data"
[ $# -lt 2 ] || mkdir -p "$2"      # OUT may be new
case "${1:-}" in
  --sums) exec "$here/program/tubes" sums ;;
  --all) exec "$here/program/tubes" write "${2:?OUT}" ;;
  ?*) exec "$here/program/tubes" write "${2:?OUT}" <(printf '%s\n' "$1") ;;
  *) sed -n '2,5p' "$0"; exit 1 ;;
esac
