#!/bin/bash
# bash build.sh DIR [PROGRAM ..]   makes the search programs v19 v20 v23 v24 v28 v29, the converter conv and the program prune (default: all) in DIR
# needs gcc and g++ (14 or later) and GMP with its C++ header gmpxx.h
# The programs compute with double numbers, and which product of a sum the compiler fuses with the addition decides their last digits. gcc 15.2.0 was used. With this version
# everything is compiled from the C and C++ sources; with another one the files of asm/ are taken in their place: the output of gcc 15.2.0 (gcc -S, same options) for the same
# sources. So the digits are the same with every version. What computes in whole numbers with GMP (hs_v1.cpp, mp_v1.cpp, the test in nx_v1.cpp) is compiled from the source by
# every version, and asm/nx.s holds only the functions of nx_v1.cpp in floating point. SOURCES=1 in the environment: compile the sources in any case; ASSEMBLER=1: take asm/ in any case.
set -eu
cd "$(dirname "$0")"; mkdir -p "$1"; D=$(cd "$1" && pwd); shift; [ $# -gt 0 ] || set -- v19 v20 v23 v24 v28 v29 conv prune
C="gcc -std=gnu23 -O3 -march=x86-64-v3"; X="g++ -std=c++20 -march=x86-64-v3"; F="-fcx-limited-range -fno-math-errno"; G="-lgmp -lstdc++ -lm"
[ "$(gcc -dumpfullversion)" = 15.2.0 ] && s=0 || s=1; [ -n "${ASSEMBLER:-}" ] && s=1; [ -n "${SOURCES:-}" ] && s=0
to_o() { local n=$1; shift; [ -s "$D/$n.o" ] || if [ $s = 1 ]; then gcc -c -o "$D/$n.o" asm/$n.s; else "$@" -c -o "$D/$n.o"; fi; }
[ -s "$D/digits.o" ] || gcc -std=gnu23 -O2 -march=x86-64-v3 -ffp-contract=off -c -o "$D/digits.o" fixed_digits.c     # four library functions with fixed digits, see there
leaf() { [ -s "$D/leaf_$1.o" ] || $C -ffp-contract=off -c -I. -I"$1" -o "$D/leaf_$1.o" bleaf_v5.c; }                  # nothing is fused here: every compiler gives the same digits
exact() { local n; for n in hs mp; do [ -s "$D/$n.o" ] || $X -O2 -c -o "$D/$n.o" ${n}_v1.cpp; done; }
last() { if [ $s = 1 ]; then to_o nx; [ -s "$D/nx_test.o" ] || $X -O3 -DEXACT_ONLY -c -o "$D/nx_test.o" nx_v1.cpp; x="nx.o nx_test.o"; else [ -s "$D/nx_whole.o" ] || $X -O3 $F -c -o "$D/nx_whole.o" nx_v1.cpp; x=nx_whole.o; fi; }
for p in "$@"; do case $p in
  v19|v20) leaf r1; to_o $p $C pd_$p.c; o="leaf_r1.o"; g="-lm";;
  v23|v24) leaf r1; exact; to_o $p $C pd_$p.c; o="leaf_r1.o hs.o mp.o"; g=$G;;
  v28) leaf r2; exact; to_o $p $C pd_$p.c; o="leaf_r2.o hs.o mp.o"; g=$G;;
  v29) leaf r2; exact; last; to_o $p $C $F pd_$p.c; o="leaf_r2.o hs.o mp.o $x"; g=$G;;
  prune) leaf r2; exact; last; to_o $p $C prune_v2.c; o="$x leaf_r2.o hs.o mp.o"; g=$G;;
  conv) leaf r1; exact; to_o $p $C conv24_26_v2.c; o="leaf_r1.o hs.o mp.o"; g=$G;;
  *) echo "unknown program $p"; exit 2;; esac
  ( cd "$D" && { gcc -static -o $p $p.o digits.o $o $g 2> /dev/null || gcc -o $p $p.o digits.o $o $g; } ); done      # where there are no static libraries: the shared ones
