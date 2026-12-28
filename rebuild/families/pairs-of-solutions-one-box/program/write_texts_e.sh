#!/bin/bash
# write_texts_e.sh OUTDIR TAG PARTDIR PROGRAM QPROGRAM: the Lean texts of one box from its certificate PARTDIR/cert.json and the results of the row tests
set -u
ME=$(dirname "$(readlink -f "$0")"); O=$1; t=$2; d=$3; NZ=$4; QNZ=${5:-}
PY=${PY:-"python3 -B"}; FL=$ME; KP=$ME; PQ=$ME
read -r w J < <($PY -c "import json,sys,re; sys.set_int_max_str_digits(0); C=json.load(open('$d/cert.json')); print(re.match(r'PKC\.F_w(\d+)\.RJ', C['chart']).group(1), C['J'])")
CH=ChartW${w}P${J}V1; s=$O/part/$t
mkdir -p $s/PK2 $s/pos $O/N3BW
$PY $FL/emit_lean1_v3dc.py $d/cert.json $CH W$t $s/PK2 > $s/emit.log 2>&1 || { echo "EMIT1_FAILED $(tail -n 2 $s/emit.log)"; exit 3; }
$PY $KP/split1_v1.py $d/cert.json W$t $CH $s/PK2 3 >> $s/emit.log 2>&1 || { echo "SPLIT_FAILED $(tail -n 2 $s/emit.log)"; exit 3; }
$PY $PQ/emit_pos_v1.py $d/cert.json $d/nzres_normW.json $CH W$t WNORM$t W${t}POS $s/pos >> $s/emit.log 2>&1 || { echo "EMITPOS_FAILED $(tail -n 2 $s/emit.log)"; exit 3; }
if [ -n "$QNZ" ] && [ -f $d/nzres_normQW.json ]; then $PY $PQ/emit_pos_v1.py $d/cert.json $d/nzres_normQW.json $CH W$t WNORMQ$t W${t}POSQ $s/pos >> $s/emit.log 2>&1 || { echo "EMITPOSQ_FAILED $(tail -n 2 $s/emit.log)"; exit 3; }; fi
if [ -f $d/nzres_normM.json ]; then $PY $PQ/emit_pos_v1.py $d/cert.json $d/nzres_normM.json $CH W$t WNORMM$t W${t}POSM $s/pos >> $s/emit.log 2>&1 || { echo "EMITPOSM_FAILED $(tail -n 2 $s/emit.log)"; exit 3; }; fi
if [ -f $d/nzres_normCW.json ]; then $PY $PQ/emit_pos_v1.py $d/cert.json $d/nzres_normCW.json $CH W$t WNORMC$t W${t}POSC $s/pos >> $s/emit.log 2>&1 || { echo "EMITPOSC_FAILED $(tail -n 2 $s/emit.log)"; exit 3; }; fi
cp $s/pos/*.lean $s/PK2/
n=0; for f in $s/PK2/*.lean; do
  g=$O/N3BW/$(basename $f); sed -E 's/PK2\.('$CH'|WNORMQ'$t'|WNORMC'$t'|WNORMM'$t'|WNORM'$t'|W'$t'[A-Za-z0-9]*)\b/N3BW.\1/g' "$f" > $g.tmp
  if [ -f $g ] && ! cmp -s $g $g.tmp; then echo "DIFFERENT_EXISTING $g"; mv $g.tmp $O/part/$(basename $f).other; else mv $g.tmp $g; n=$((n + 1)); fi
done
$PY $ME/wlean_e1.py $O $t $d $NZ $QNZ || { echo WLEAN_FAILED; exit 3; }
echo "$t w $w J $J kit files $n; N3BW now $(ls $O/N3BW | wc -l) files"; ls $O/N3BW
