#!/bin/bash
# build.sh DIR: once; DIR/chain becomes the working copy of the programs in chain/, their four C libraries compiled. CC and CXX name other compilers (C23 with _BitInt: gcc 14 or newer, clang 16 or newer).
set -eu; H=$(cd "$(dirname "$0")" && pwd); [ ! -e "$1/chain" ] || { echo "$1/chain exists"; exit 2; }; mkdir -p "$1"; D=$(cd "$1" && pwd); N="$D/.chain.part$$"
cp -r "$H/chain" "$N"; chmod -R u+w "$N"; "${PYTHON:-python3}" - "$N" "$D/chain" <<'END'
import hashlib, os, re, sys
for d, _, fs in os.walk(sys.argv[1]):
    for f in fs:
        p = os.path.join(d, f); b = open(p, 'rb').read()
        if b'@ROOT@' in b: open(p, 'wb').write(b.replace(b'@ROOT@', sys.argv[2].encode()))
P = {}
for d, _, fs in os.walk(sys.argv[1]):
    for f in fs:
        p = os.path.join(d, f); t = open(p, 'rb').read()
        if b'@PIN:' in t: P[p] = set(re.findall(rb'@PIN:([^@]+)@', t))
while P:
    p = next(p for p in P if not any(os.path.join(sys.argv[1], q.decode()) in P for q in P[p])); t = open(p, 'rb').read()
    for q in P.pop(p): t = t.replace(b'@PIN:' + q + b'@', hashlib.sha256(open(os.path.join(sys.argv[1], q.decode()), 'rb').read()).hexdigest()[:16].encode())
    open(p, 'wb').write(t)
END
C="${CC:-gcc} -std=gnu23 -O2 -march=x86-64-v3 -fPIC -shared -w"; cd "$N"
one() { local s; s=$(find . -name "$1"); [ -n "$s" ]; $2 "$s" -o "$(dirname "$s")/$3"; }
one tmfast_v3.c "$C" tmfast_core_v3.so; one tmgen_v2.c "$C" tmgen_core_v2.so; one mixtm4c_v3.c "$C" mixtm4c_v3.so; one pm_fast_v1.cpp "${CXX:-g++} -O3 -march=x86-64-v3 -fPIC -shared -w" libpm_fast_v1.so
"${PYTHON:-python3}" -c 'import os, sys; os.rename(*sys.argv[1:])' "$N" "$D/chain" 2> /dev/null || { rm -rf "$N"; [ -e "$D/chain" ]; }          # one step; of two calls at once the first one stands
echo "ready: $D/chain"
