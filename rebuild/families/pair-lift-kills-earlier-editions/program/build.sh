#!/bin/bash
# build.sh SRC KIT : builds the ten small C parts into KIT/kb (gcc 15; with gcc 15.2.0 they come out byte for byte as the ones that were in use),
#                    then lays KIT/kbo beside it: the same folder with the older helpers for fresh records, for the editions before 46
set -eu; S=$(cd "$1" && pwd); K=$(cd "$2" && pwd); B=$K/kb; CC=${CC:-gcc}; V="-O3 -march=x86-64-v3 -fPIC -shared"; N="-fno-tree-vectorize -fno-tree-slp-vectorize -fno-tree-loop-vectorize"; cd "$S"
mkdir -p "$B/pm/fast" "$B/src/s28/tools" "$B/src/s03/bin"
$CC $V -o "$B/pm/fast/mkcore_v2.so" mkcore_v2.c -lm; $CC -std=gnu23 $V -o "$B/pm/fast/mkcore_v3.so" mkcore_v3.c -lm
$CC -std=gnu23 $V $N -o "$B/pm/fast/vkins_v2.so" vkins_v2.c -lm; $CC -std=gnu23 $V $N -o "$B/pm/fast/wkins_v1.so" wkins_v1.c -lm
$CC -std=gnu23 $V -ffp-contract=off -o "$B/pm/fast/ecov_v1.so" ecov_v1.c -lm; $CC -std=gnu23 $V -ffp-contract=off -fno-builtin-pow -o "$B/pm/fast/dcov_v1.so" dcov_v1.c -lm
$CC $V -o "$B/src/s28/tools/tmfast_core_v3.so" tmfast_v3.c; $CC $V -o "$B/src/s28/tools/tmgen_core_v2.so" tmgen_v2.c; $CC $V -o "$B/pm/mixtm4c_v3.so" mixtm4c_v3.c
$CC -O2 -w -ffp-contract=off -fno-builtin-pow -fno-builtin-log2 -o "$B/src/s03/bin/cscore_v5" cscore_v5.c -Wl,-Bstatic -lgmp -Wl,-Bdynamic -lm
chmod +x "$B"/src/s03/bin/*; cp -r "$B" "$K/kbo"; cp -r "$K/older/." "$K/kbo/pm/"
