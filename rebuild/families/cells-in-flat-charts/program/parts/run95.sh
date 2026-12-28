#!/bin/bash
# one zero in the chart U (t, p, V) in front of S(0;2,3), region law value g >= PLANE (env, a/b) and, when given, g <= TOP: place95.py with walls in p, g = 1 + 4 p^3 (lower wall strictly below the plane, upper wall strictly above: the plane lies inside the last boxes); LIST = in/<cell>_<true zone>.blist
set -u; H0=$(cd "$(dirname "$0")" && pwd); export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 CHART=U SURF=023 HALF=${HALF:--} S0=${S0:-.05}; mkdir -p out; PY=${PY3:-python3}
w() { $PY -c "
import sys
from fractions import Fraction as Q
v = Q('$1'); up = $2; q = round(float((v - 1) / 4) ** (1 / 3) * 2 ** 20); f = lambda q: 1 + 4 * Q(q, 1 << 20) ** 3
while f(q) >= v: q -= 1
while f(q + 1) < v: q += 1
if up:
    while f(q) <= v: q += 1
q = Q(q, 1 << 20); print('%d/%d' % (q.numerator, q.denominator))"; }
export GMIN=$(w $PLANE 0); [ -n "${TOP:-}" ] && export GMAX=$(w $TOP 1); R=$(ls -d ${KITS:-/nonexistent}/gcs/resume95*/resume 2>/dev/null | tail -n 1); [ -n "$R" ] && [ -s $R/$1.pkl ] && export RESUME=$R/$1.pkl; [ -n "${RESUMEF:-}" ] && export RESUME=$RESUMEF
echo "plane $PLANE top ${TOP:--}: walls p >= $GMIN p <= ${GMAX:--}" > k0.txt
$PY -u -B $H0/place95.py $H0/in/$1.blist $2 out $3 $4 > log.txt 2>&1; rc=$?; cat k0.txt out/k.txt > k.txt 2>/dev/null; [ $rc = 0 ] || tail -n 4 log.txt | tee -a k.txt; tail -n 5 k.txt; exit $rc
