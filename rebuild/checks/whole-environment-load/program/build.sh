#!/bin/bash
# build.sh [OUT]: builds the two programs out of the texts beside it, needs lean and leanc in PATH and gcc (CC). Results OUT/fastcheck-whole and OUT/fastcheck-both (default: out beside this script)
set -u; B=$(cd "$(dirname "$0")" && pwd); O=${1:-$B/out}; T=${LEAN_SYSROOT:-$(lean --print-prefix)}; mkdir -p "$O" && cd "$O" || exit 1
for f in ftab fmap; do ${CC:-gcc} -O3 -march=x86-64-v3 -c -I "$T/include" -o $f.o "$B/$f.c" || exit 2; done; ${CC:-gcc} -O2 -c -I "$T/include" -o shastr.o "$B/shastr.c" || exit 2
one() { d=$1 p=$2; shift 2; mkdir -p $d && cd $d && cp "$B/$d/FastCheck.lean" . && lean -c FastCheck.c FastCheck.lean > lean.txt 2>&1 || { echo "$p: lean ended with a fault, see $O/$d/lean.txt"; return 3; }; leanc -O2 -o ../$p FastCheck.c "$@" -lpthread > link.txt 2>&1 || { echo "$p: the link ended with a fault, see $O/$d/link.txt"; return 4; }; echo "built $p, $(sha256sum < ../$p | cut -c1-64)"; }
( one whole-form fastcheck-whole ../ftab.o ../fmap.o ) & a=$!; ( one both-forms fastcheck-both ../ftab.o ../fmap.o ../shastr.o ) & b=$!; wait $a; r=$?; wait $b || r=$?; exit $r
