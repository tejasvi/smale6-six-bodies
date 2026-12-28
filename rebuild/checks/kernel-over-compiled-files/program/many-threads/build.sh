#!/bin/bash
# build.sh: the program bulk from src/Bulk.lean and src/sha.c, native code, needs lean and leanc in PATH and gcc (CC). Result out/bulk
B=$(cd "$(dirname "$0")" && pwd); T=${LEAN_SYSROOT:-$(lean --print-prefix)}; mkdir -p "$B/${OUT:-out}" && cd "$B/${OUT:-out}" || exit 1
lean --root=../src -DElab.async=false -o Bulk.olean -c Bulk.c ../src/Bulk.lean && leanc -O3 -DNDEBUG -c -o Bulk.o Bulk.c && ${CC:-gcc} -O3 -fPIC -I "$T/include" -DGITHASH="\"$(lean --githash)\"" -c -o sha.o ../src/sha.c && leanc -o bulk Bulk.o sha.o && echo "built $(stat -c %s bulk) bytes"
