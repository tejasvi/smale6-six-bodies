#!/bin/bash
# build.sh DIR: a working copy of the chain in DIR: the programs with their paths filled in, and the eight C programs compiled out of their sources (gcc 13 or newer, GMP); CORES=DIR takes finished cores out of another working copy, for a machine without a compiler
set -eu; here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; run=$(cd "$1" && pwd); CC=${CC:-gcc}
cp -r "$here/chain/." "$run/"
python3 -I - "$run" <<'PY'
import hashlib, os, re, sys
r = sys.argv[1]; pin = re.compile(rb'@PIN:([^@]+)@'); todo = []
for d, _, fs in os.walk(r):
    for f in fs:
        p = os.path.join(d, f); b = open(p, 'rb').read()
        if b'@ROOT@' in b: open(p, 'wb').write(b.replace(b'@ROOT@', r.encode()))
        if pin.search(b): todo.append(p)
# some programs check the versions of their neighbours: fill in the checksums of the files as they stand here, neighbours without open pins first
while todo:
    now = [p for p in todo if not any(os.path.join(r, q.decode()) in todo for q in pin.findall(open(p, 'rb').read()))]
    if not now: sys.exit('pins in a circle: %s' % todo)
    for p in now:
        b = open(p, 'rb').read(); open(p, 'wb').write(pin.sub(lambda m: hashlib.sha256(open(os.path.join(r, m.group(1).decode()), 'rb').read()).hexdigest()[:16].encode(), b))
    todo = [p for p in todo if p not in now]
PY
V="$run/p10/v26fast"; F="-std=gnu23 -O3 -march=x86-64-v3 -fPIC -shared"; NV="-fno-tree-vectorize -fno-tree-slp-vectorize -fno-tree-loop-vectorize"
if [ -n "${CORES:-}" ]; then for x in p10/v26fast/mkcore_v2.so p10/v26fast/vkins_v2.so p10/v26fast/wkins_v1.so p10/v26fast/ecov_v1.so p10/v26fast/dcov_v1.so p21/tools/tmfast_core_v3.so p21/tools/tmgen_core_v2.so p03/bin/cscore_v5; do mkdir -p "$(dirname "$run/$x")"; cp "$CORES/$x" "$run/$x"; done; T="$run/p21/tools"; else
(cd "$V"; $CC $F -o mkcore_v2.so mkcore_v2.c -lm; $CC $F $NV -o vkins_v2.so vkins_v2.c -lm; $CC $F $NV -o wkins_v1.so wkins_v1.c -lm; $CC $F -ffp-contract=off -o ecov_v1.so ecov_v1.c -lm; $CC $F -ffp-contract=off -fno-builtin-pow -o dcov_v1.so dcov_v1.c -lm)
T="$run/p21/tools"; (cd "$T"; $CC -O3 -march=x86-64-v3 -fPIC -shared -o tmfast_core_v3.so tmfast_v3.c -lm; $CC -O3 -march=x86-64-v3 -fPIC -shared -o tmgen_core_v2.so tmgen_v2.c -lm)
mkdir -p "$run/p03/bin"; (cd "$run/p03/c"; $CC -O2 -w -ffp-contract=off -fno-builtin-pow -fno-builtin-log2 -o ../bin/cscore_v5 cscore_v5.c -lgmp -lm); fi
for d in p21/fast p27/k1kit_v7/fast5; do if [ -d "$run/$d" ]; then cp "$T/tmfast_core_v3.so" "$T/tmgen_core_v2.so" "$run/$d/"; fi; done
printf '#!/bin/bash\nexec "%s/p03/bin/cscore_v5" "$@"\n' "$run" > "$run/p03/bin/cscore_v5_bundle.sh"; chmod +x "$run/p03/bin/cscore_v5" "$run/p03/bin/cscore_v5_bundle.sh"
echo ready > "$run/READY"
