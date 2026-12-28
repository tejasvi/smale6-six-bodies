#!/bin/bash
# bash make.sh MODULE OUT       writes the Lean text of MODULE to OUT/MODULE.lean
# bash make.sh @LIST OUT        the same for every module named in the file LIST, one name a line
# bash make.sh --all OUT [K N]  all 24,810 texts (K N: only every N-th box; the shares are K = 0 to N-1)
# bash make.sh --sums [K N]     writes nothing, prints module and SHA-256 of every text
# bash make.sh --names          prints the names of all modules
# Needs zstd and a C++17 compiler (CXX, default g++). Reads only this folder and writes nothing into it: the program is compiled into a temporary folder; BUILD=<folder> keeps it there for many calls.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
if [ -n "${BUILD:-}" ]; then mkdir -p "$BUILD"; B=$(cd "$BUILD" && pwd); else B=$(mktemp -d); trap 'rm -rf "$B"' EXIT; fi; P="$B/far_records"
[ -x "$P" ] || { "${CXX:-g++}" -std=c++17 -O3 -march=native -ffp-contract=off -pthread -o "$P.$$" "$here/program/far_records.cpp" && mv "$P.$$" "$P"; }
case "${1:-}" in
  --names) "$P" "$here/data" names ;;
  --sums) shift; "$P" "$here/data" sums "$@" ;;
  --all) shift; mkdir -p "${1:?OUT}"; "$P" "$here/data" all "$@" ;;
  @*) mkdir -p "${2:?OUT}"; "$P" "$here/data" write "$2" "${1#@}" ;;
  ?*) mkdir -p "${2:?OUT}"; "$P" "$here/data" write "$2" <(printf '%s\n' "$1") ;;
  *) sed -n '2,7p' "$0"; exit 1 ;;
esac
