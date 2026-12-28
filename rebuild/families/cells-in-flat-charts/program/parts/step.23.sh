#!/bin/bash
# the last module (cover test) gets the outside test in natural numbers with only the walls that decide a box (vfast_v1.py, block_FWSE.lean: lemma outF_outM; statements cov and cell unchanged); its old text once more if it does not pass. Old header:
# also for the members step (exported). Old header:

# cure for code 8), (b) member_zk_v2.sh reads the EXTRA_STEPS.tsv of this kit folder.
# the generator with small boxes of half width 2^-52 (flat_cellK_v1gh.py, fwb1_onebox_fine2_v1.py; own copy of the folder gen in the task), and the local bound (post_zs_v2.sh) only with POST=1.
# kit ZS_v1 with the library FWSE and its generator; result file of place62 with CHART=S): cwd = its own folder.

# ID = LIB: builds the library FWSE itself (15 modules) with the same signs; LIB<n>: the modules of lib_list<n>.txt over the library of the kit.  Kit: gcs/ZENV_v1 (with ZPATCH_v28 over it, setup_cell_v1.sh) and the newest gcs/ZW_v<n>/zw (gen, lib).
set -u; LQ=; ID=$1; PK=${2:--}; PAR=${3:-4}; TREE=${4:--}; R=${KROOT:-$KITS/gcs}; ZE=$R/ZENV_v1/zenv; ZW=$(ls -d $R/ZS_v*/zs | sort -V | tail -n 1); B=$ZE/zpin; W=$PWD; E=$W/lean; S=$E/src; O=$W/o; PY=$PY3; t0=$(date +%s)
export PYTHONDONTWRITEBYTECODE=1 PYTHONINTMAXSTRDIGITS=0 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 UTR=$ZE/tubes; mkdir -p $E/out/FWSE/UZ $S/FWSE $E/b $O; FR=$ZW/lib/xout:$ZE/lean/out:$ZE/zpkit1:$ZE/front_grp_v1; grc=0; CF=-; BD=
lk() { for f in $ZW/lib/out/FWSE/*.olean; do ln -sfn $f $E/out/FWSE/; done; }
if [ "$ID" = LIB ]; then cp $ZW/lib/lib_list.txt $O/all.txt; FR=$FR:$ZE/c4u/out:$ZE/c4u/ext; for m in $(cut -f1 $O/all.txt); do cp $ZW/lib/src/FWSE/${m#FWSE.}.lean $S/FWSE/; done; TREE=library
elif [[ $ID =~ ^LIB[0-9]+$ ]]; then lk; cp $ZW/lib/lib_list${ID#LIB}.txt $O/all.txt; FR=$FR:$ZE/c4u/out:$ZE/c4u/ext; for m in $(cut -f1 $O/all.txt); do p=${m//.//}; mkdir -p $S/$(dirname $p) $E/out/$(dirname $p); cp $ZW/lib/src/$p.lean $S/$p.lean; [ -e $E/out/$p.olean ] && { echo "$m stands in the library already"; exit 4; }; done; TREE=library
elif [[ $PK == *.gz ]]; then
  lk; LQ=q; H1=$(cd "$(dirname "$0")" && pwd); cp -r $ZW/gen $W/gen; cp $H1/flat_cellK_v1gh.py $H1/fwb1_onebox_fine2_v1.py $W/gen/py/
  for FZ in ${FZK:-1 0}; do   # v2: first the converter makes the kill numbers (FZFAST=1, Lean checks them); when it leaves a box in the old form or stops, once more with exact numbers (FZFAST=0):
    FZFAST=$FZ PYTHONPATH=$B $PY -B $W/gen/py/flat_cellK_v1gh.py $ID $S $O $PAR $PK > $O/make.log 2>&1; grc=$?; [ $grc = 0 ] || break
    cp $O/build_cell.txt $O/all.txt; PYTHONPATH=$B $PY -B $ZW/gen/py/fz_flat_v2.py $S $PAR $ZW/lib/src/FWSE $O/all.txt > $O/conv.log 2>&1 && CF=fast || { CF=conv_failed; grc=9; }; awk '{print $2}' $O/SUMMARY_cell.txt > $O/tree.txt
    [ $CF = fast ] && ! grep -q '	OLD	' $O/conv.log && break; [ $FZ = 1 ] && { grc=0; CF=-; cp $O/conv.log $O/conv_first.log; mkdir -p $O/first; mv $S/FWSE $O/first/; mkdir -p $S/FWSE; [ -d $E/unmerged_fz ] && mv $E/unmerged_fz $E/unmerged_fz_first; }
  done
else
  lk
  for FZ in 1 0; do   # FZFAST=1: the converter makes the kill numbers (Lean checks them); once more with FZFAST=0 when it leaves a box in the old form or stops
    FZFAST=$FZ $PY -B $ZW/gen/py/flat_cell_v3e.py $ID $PK $S $O $PAR > $O/make.log 2>&1; grc=$?; [ $grc = 0 ] || break
    cp $O/build.txt $O/all.txt; cp $O/all.txt $O/all_old.txt; CF=old; mkdir -p $O/keep; cp -a $S/FWSE $O/keep/
    if PYTHONPATH=$B $PY -B $ZW/gen/py/fz_flat_v1.py $S $PAR $ZW/lib/src/FWSE $O/all.txt > $O/conv.log 2>&1; then CF=fast; else CF=conv_failed; cp -a $O/keep/FWSE $S/; cp $O/all_old.txt $O/all.txt; fi
    [ $CF = fast ] && ! grep -q '	OLD	' $O/conv.log && break; [ $FZ = 1 ] && { mkdir -p $O/first; mv $S/FWSE $O/first/; mkdir -p $S/FWSE; }
  done
fi
[ $grc = 0 ] && [[ ! $ID =~ ^LIB[0-9]*$ ]] && { $PY -I -B $(cd "$(dirname "$0")" && pwd)/split_ok_v1.py $S $ID $O/all.txt > $O/split.log 2>&1 || echo "SPLIT FAILED, the module T stays whole" >> $O/split.log; }
v=$S/FWSE/UZ/V$LQ$ID.lean; HK=$(cd "$(dirname "$0")" && pwd); if [ $grc = 0 ] && [ -s $v ] && $PY -I -B $HK/vfast_v1.py $v $HK $O/V_new.lean > $O/vfast.log 2>&1; then cp $v $O/V_old.lean; mv $O/V_new.lean $v; fi   # the last module: outside test in natural numbers
[ $grc = 0 ] || { echo "no texts, code $grc"; tail -n 3 $O/make.log $O/conv.log 2> /dev/null | cut -c1-300; exit 5; }
exit 0
