#!/bin/bash
set -u; export SHARE=${6:-}
B=@ROOT@/p16/k1h6; PY=${FLEET_PY:-python3}; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONWARNINGS=ignore
export PYTHONPATH=$B/py${PYTHONPATH:+:$PYTHONPATH} DI=${DI:-5} V6C=${V6C:-12} FARMAX=${FARMAX:-0.1} FAR2MAX=${FAR2MAX:-0.02}
export DZ=${DZ:-1} TREE=${TREE:-0} HD=${HD:-12} OWN=${OWN:-0} HALF=${HALF:-0} K1_CLS=012345 K1_DO=${K1_DO:-10} REGSECS=${REGSECS:-240} PAIRSECS=${PAIRSECS:-60}
echo "start $(date -u +%FT%TZ) box ${FLEET_BOX:-?} pack $1 lines $2 +$3"
case $1 in *.gz) zcat $1;; *) cat $1;; esac | sed -n "$2,$(($2 + $3 - 1))p" > pack.jsonl
$PY -I - <<'PY' || { echo "PACK LINES NOT USABLE"; exit 3; }
import json, sys
rec, rows = {}, []
for l in open('pack.jsonl'):
    d = json.loads(l); w = [d['mylift']] if d.get('mylift') else sorted(d['want_lifts']) if d.get('want_lifts') else [x for x in 'AB' if x in d['lifts']]; m = d['lean']
    if d.get('chart', 'factored_mix1') != 'factored_mix1' or len(m) < 3: sys.exit('not a factored record: %s' % d['id'])
    q = rec.setdefault(d['id'], dict(id=d['id'], chart='factored_mix1', box=d['box'], seed=d['seed'], radii=d['radii'], orders=d['orders'], kit=d['kit'], lean=[m[0], m[1], m[2]], claims=d.get('claims'), lifts='')); q['lifts'] = ''.join(sorted(set(q['lifts']) | set(w)))
    rows += ['\t'.join([d['id'], x, 'pack', '-', m[0], m[2]]) for x in w]
open('list.tsv', 'w').write('\n'.join(dict.fromkeys(rows)) + '\n'); open('recs.jsonl', 'w').write(''.join(json.dumps(r) + '\n' for r in rec.values()))
PY
if [ -n "${5:-}" ]; then
  awk -F'\t' '{print "\"cert_id\": \"" $1 "\", \"lift\": \"" $2 "\""}' list.tsv > want.txt; case $5 in *.gz) zcat $5;; *) cat $5;; esac | grep -F -f want.txt > earlier.jsonl; [ -s earlier.jsonl ] && export CONT=$PWD/earlier.jsonl; echo "earlier lines $(wc -l < earlier.jsonl)"
fi
n=$(wc -l < list.tsv); $PY -B $B/py/cpuclock_v1.py @ROOT@/p02/py/full_lift_v19y.py list.tsv 1 $n recs.jsonl . ${4:-1800} > run.log 2> err.log; rc=$?
echo "PACK rc $rc lifts $n: $(awk '{print $3}' run.log 2>/dev/null | sort | uniq -c | tr '\n' ' ') end $(date -u +%FT%TZ)"; [ $rc = 0 ] && [ "$(wc -l < state.jsonl)" = "$n" ]
