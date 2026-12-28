#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean file of MODULE to OUT/MODULE.lean
# bash make.sh ALL OUT      writes all files of all slices, one slice on each processor
# The program is compiled at the first call (CC=clang bash make.sh .. takes another compiler); LOCK_TREE=/path/lock_tree uses a compiled one.
set -eu -o pipefail
mkdir -p "$2"
out=$(cd "$2" && pwd)
m=$1
cd "$(dirname "$0")"
b=${LOCK_TREE:-${TMPDIR:-/tmp}/lock_tree_$(id -u)_$(cksum < program/lock_tree.c | tr ' ' _)}
if [ ! -x "$b" ]; then "${CC:-cc}" -O2 -ffp-contract=off -o "$b.$$" program/lock_tree.c -lm; mv "$b.$$" "$b"; fi
export b out
one() { zstd -q -dc --long=27 "$1" | "$b" /dev/stdin "$out" ${2:+"$2"}; }
export -f one
case "$m" in
  ALL) printf '%s\n' data/*.txt.zst | xargs -P "$(getconf _NPROCESSORS_ONLN)" -I{} bash -c 'set -eu -o pipefail; one {}' ;;
  *S*M*_v[36]) t=data/${m%M*}.txt.zst; [ -s "$t" ] || { echo "no table for $m" >&2; exit 2; }; one "$t" "$m" ;;
  *) echo "this program writes no file $m" >&2; exit 2 ;;
esac
