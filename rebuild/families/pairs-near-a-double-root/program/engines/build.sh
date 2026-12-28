#!/bin/bash
# build.sh ENGINE|all DIR          builds the search engines into DIR: rtk22c rtk22f rtk22g rtk22i rtk22j rtkpm5 rtkpm6 rtkpm9 rtkpmA rtkpmC rtkpmD rtkpmE rtkpmG rtkpmH rtkpmI rtkpmJ
# The last digit of a floating-point number can decide which cut a search takes. So the engines are assembled from asm/, the output of the compiler that was used (GCC 15.2, x86-64-v3) for the sources in src/, and the
# routines whose last digits differ between C libraries come from fixed_digits.c (which takes in same_digits.c, complex_steps.c, exp2_arm.c, cube_root_glibc.c: origin and licence in their heads), long whole numbers from whole_numbers.c
# (written for this folder; it has the names of the functions of the library GMP, which was used first). asm/ is compiler output of src/ with the templates of the compiler's C++ library in it; the GCC Runtime Library Exception allows to pass it on. COMPILE=1 compiles src/ with your own compiler instead; with another version of GCC some certificates may come out different.
# Needs: gcc and g++ (any version that knows x86-64-v3) with their library quadmath, zstd; a processor with AVX2 and FMA.
set -eu; H=$(cd "$(dirname "$0")" && pwd); D=$2; mkdir -p "$D"; T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
if [ "$1" = all ]; then for e in 22c 22f 22g 22i 22j pm5 pm6 pm9 pmA pmC pmD pmE pmG pmH pmI pmJ; do bash "$0" rtk$e "$D"; done; exit; fi
case $1 in rtk22?) k=${1#rtk22}; s=engine_rtk22.cpp n=48;; rtkpm5) k=t5; s=engine_pm.cpp n=384;; rtkpm?) k=t${1#rtkpm}; s=engine_pm6.cpp n=384;; *) echo "no such engine: $1"; exit 2;; esac
if [ "${COMPILE:-0}" = 1 ]; then
  if [ $k = c ]; then F="-O2 -march=x86-64-v3 -fno-math-errno -fno-trapping-math"; else F="-O3 -march=x86-64-v3"; fi
  (cd "$H/src/$k" && g++ -std=c++20 $F -fopenmp -DNDR=$n -c -o "$T/e.o" $s && g++ -std=c++20 -O2 -march=x86-64-v3 -fno-math-errno -fno-trapping-math -c -o "$T/k.o" kpcore.cpp)
else for f in $k kpcore; do zstd -dcq "$H/asm/$f.s.zst" > "$T/$f.s"; done; g++ -c -o "$T/e.o" "$T/$k.s"; g++ -c -o "$T/k.o" "$T/kpcore.s"; fi
gcc -std=gnu2x -O2 -march=x86-64-v3 -ffp-contract=off -c -o "$T/d.o" "$H/fixed_digits.c"; gcc -std=gnu2x -O2 -march=x86-64-v3 -c -o "$T/w.o" "$H/whole_numbers.c"
g++ -fopenmp -static -o "$D/$1.part" "$T/e.o" "$T/k.o" "$T/d.o" "$T/w.o" -lquadmath 2> "$T/log" || g++ -fopenmp -o "$D/$1.part" "$T/e.o" "$T/k.o" "$T/d.o" "$T/w.o" -lquadmath || { cat "$T/log"; exit 1; }
mv "$D/$1.part" "$D/$1"; echo "built $1"
