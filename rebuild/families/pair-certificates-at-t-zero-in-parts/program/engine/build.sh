#!/bin/bash
# build.sh search|records FILE: builds the search program or the record program. The last digit of a floating-point number can decide which cut a search takes. So the search, and the function that both programs use for a new certificate (kpcore),
# are assembled from *.s.zst, the output of the compiler that was used (GCC 15.2, x86-64-v3) for the sources in src/, and the functions whose last digits differ between C libraries come from fixed_digits.c (it takes in same_digits.c, complex_steps.c,
# exp2_arm.c, cube_root_glibc.c: origin and licence in their heads), long whole numbers from whole_numbers.c (it has the names of the functions of the GMP library that the sources call, and nothing of that library). records.cpp is compiled: every fused
# step is written out in it. The templates of the compiler's C++ library in *.s.zst may be passed on by the GCC Runtime Library Exception.
# Needs: gcc and g++ (any version that knows x86-64-v3) with their library quadmath, zstd; a processor with AVX2 and FMA.
set -eu; H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$(dirname "$2")"; T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
zstd -dcq "$H/kpcore.s.zst" > "$T/kpcore.s"; g++ -c -o "$T/kpcore.o" "$T/kpcore.s"
if [ "$1" = search ]; then zstd -dcq "$H/search.s.zst" > "$T/m.s"; g++ -c -o "$T/m.o" "$T/m.s"; else g++ -std=gnu++17 -O2 -march=x86-64-v3 -ffp-contract=off -c -o "$T/m.o" "$H/records.cpp"; fi
gcc -std=gnu2x -O2 -march=x86-64-v3 -ffp-contract=off -c -o "$T/d.o" "$H/fixed_digits.c"; gcc -std=gnu2x -O2 -march=x86-64-v3 -c -o "$T/w.o" "$H/whole_numbers.c"; q="$2.part$$"
g++ -fopenmp -static -o "$q" "$T/m.o" "$T/kpcore.o" "$T/d.o" "$T/w.o" -lquadmath 2> "$T/log" || g++ -fopenmp -o "$q" "$T/m.o" "$T/kpcore.o" "$T/d.o" "$T/w.o" -lquadmath || { cat "$T/log"; exit 1; }
mv "$q" "$2"
