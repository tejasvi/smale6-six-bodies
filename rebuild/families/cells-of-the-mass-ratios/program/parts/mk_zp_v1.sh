#!/bin/bash
# mk_zp_v1.sh ZPIN FOLDER (farCensusZI1L-3, 2026-12-25): cure for code 6 without cutting); nothing in ZPIN is touched
set -eu; Z=$1; D=$2; H=$(cd "$(dirname "$0")" && pwd); mkdir -p $D; for f in $Z/*; do case $(basename $f) in fwb1_cellK_v1.py|fwb1_cellK_turn_v1.py) ;; *) ln -sfn $f $D/$(basename $f);; esac; done
for g in fwb1_cellK_v1.py fwb1_cellK_turn_v1.py; do [ -s $Z/$g ] || continue; sed "s#/fwb1_pair_v3.py'#/fwb1_pairR_v4.py'#" $Z/$g > $D/$g; grep -q "/fwb1_pairR_v4.py'" $D/$g || { echo "$g not changed"; exit 1; }; done
cp $H/fwb1_pairR_v4.py $H/fwb1_pair71_v4.py $D/; echo "zp ready $D"
