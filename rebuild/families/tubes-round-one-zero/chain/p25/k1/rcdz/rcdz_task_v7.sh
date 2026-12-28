#!/bin/bash
set -u
n=$((10#$1)); I=$(ls -d $FLEET_KIT/box/wpk* | head -n 1); V=@ROOT@/p20/sz/vmkit; X=@ROOT@/p27/core3; R=@ROOT@/p25/k1/rcdz
export VM_TOOLS=$V K1_EMIT10=$V/k1_emit_v10.py K1_KIT=@ROOT@/p27/k1kit_v7 K1_SW3=@ROOT@/p25/k1/v6lean/tools/k1_emit_sw3.py VM_PREFIX=RCDC VM_CHUNK=c VM_COST=${VM_COST:-900} VM_HOURS=1000 VM_LIFTS=100000 PYTHONDONTWRITEBYTECODE=1
mkdir -p o q in; k=$(printf %04d $((n - 10000))); gzip -dc $I/w$k.jsonl.gz > in/w$n.jsonl && gzip -dc $I/w$k.rec.jsonl.gz > in/w$n.rec.jsonl || exit 1
$FLEET_PY -I $X/law_check_v4.py law.tsv in/w$n.jsonl > law.txt 2> err.log || exit 1; grep -v '^file' law.tsv | cut -f2,3 | sort -u > LAWBAD.tsv
VM_CENS=in/w$n.rec.jsonl $FLEET_PY -B @ROOT@/p16/cfel/vm_chunk_v8r.py $n $PWD/o $V/okform_gcall.tsv $X/UNIT_SHA_v2.tsv.gz in/w$n.jsonl > run.log 2>> err.log || exit 1
$FLEET_PY -I $R/fastify_rc_v2.py o q LAWBAD.tsv >> run.log 2>> err.log || exit 1
[ -d q/RCDZ$n ] && { $FLEET_PY -I $R/widen_text_v1.py q/RCDZ$n in/w$n.rec.jsonl >> run.log 2>> err.log || exit 1; }
[ -d q/RCDZ$n ] && (cd q/RCDZ$n && sha256sum -c SOURCES.sha256 > /dev/null) 2>> err.log || exit 1
for f in man.tsv ROWS_FORM.tsv CENSUS.tsv SOURCES.sha256 DROPPED.tsv; do cp q/RCDZ$n/$f . || exit 1; done
tar -C q -cf - RCDZ$n | zstd -q -T1 -6 -o c.tar.zst.part && mv c.tar.zst.part c.tar.zst || exit 1
echo "lines $(wc -l < in/w$n.jsonl) rows $(($(wc -l < man.tsv) - 1)) dropped $(wc -l < DROPPED.tsv) modules $(wc -l < SOURCES.sha256) packed $(stat -c %s c.tar.zst)" >> run.log; tail -n 1 run.log
