#!/bin/bash
# = v3 and: the check of the box tree is cut into parts by split_ok_v1.py (the union module of a cell above 2,500 boxes was killed for memory); v3 = v2 and: boxes with one AND two zeros, a list of zeros) goes through flat_cellK_v1.py and fz_flat_v2.py, record FWSW.UZ.q<ID>.cell, members with fwz_gen_wL.py): cwd = its own folder.

# ID = LIB: builds the library FWSW itself (15 modules) with the same signs; LIB<n>: the modules of lib_list<n>.txt over the library of the kit.  Kit: gcs/ZENV_v1 (with ZPATCH_v28 over it, setup_cell_v1.sh) and the newest gcs/ZW_v<n>/zw (gen, lib).
set -u; LQ=; ID=$1; PK=${2:--}; PAR=${3:-4}; TREE=${4:--}; R=${KROOT:-$KITS/gcs}; ZE=$R/ZENV_v1/zenv; ZW=$(ls -d $R/ZW_v*/zw | sort -V | tail -n 1); B=$ZE/zpin; W=$PWD; E=$W/lean; S=$E/src; O=$W/o; PY=$PY3; t0=$(date +%s)
export PYTHONDONTWRITEBYTECODE=1 PYTHONINTMAXSTRDIGITS=0 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 UTR=$ZE/tubes; mkdir -p $E/out/FWSW/UZ $S/FWSW $E/b $O; FR=$ZE/lean/out:$ZE/zpkit1:$ZE/front_grp_v1; grc=0; CF=-; BD=
lk() { for f in $ZW/lib/out/FWSW/*.olean; do ln -sfn $f $E/out/FWSW/; done; }
if [ "$ID" = LIB ]; then cp $ZW/lib/lib_list.txt $O/all.txt; for m in $(cut -f1 $O/all.txt); do cp $ZW/lib/src/FWSW/${m#FWSW.}.lean $S/FWSW/; done; TREE=library
elif [[ $ID =~ ^LIB[0-9]+$ ]]; then lk; cp $ZW/lib/lib_list${ID#LIB}.txt $O/all.txt; FR=$FR:$ZE/c4u/out:$ZE/c4u/ext; for m in $(cut -f1 $O/all.txt); do cp $ZW/lib/src/FWSW/${m#FWSW.}.lean $S/FWSW/; [ -L $E/out/FWSW/${m#FWSW.}.olean ] && { echo "$m stands in the library already"; exit 4; }; done; TREE=library
elif [[ $PK == *.gz ]]; then
  lk; FZFAST=1 PYTHONPATH=$B $PY -B $ZW/gen/py/flat_cellK_v1.py $ID $S $O $PAR $PK > $O/make.log 2>&1; grc=$?; LQ=q
  if [ $grc = 0 ]; then cp $O/build_cell.txt $O/all.txt; PYTHONPATH=$B $PY -B $ZW/gen/py/fz_flat_v2.py $S $PAR $ZW/lib/src/FWSW $O/all.txt > $O/conv.log 2>&1 && CF=fast || { CF=conv_failed; grc=9; }; awk '{print $2}' $O/SUMMARY_cell.txt > $O/tree.txt; fi
else
  lk
  for FZ in 1 0; do   # FZFAST=1: the converter makes the kill numbers (Lean checks them); once more with FZFAST=0 when it leaves a box in the old form or stops
    FZFAST=$FZ $PY -B $ZW/gen/py/flat_cell_v3e.py $ID $PK $S $O $PAR > $O/make.log 2>&1; grc=$?; [ $grc = 0 ] || break
    cp $O/build.txt $O/all.txt; cp $O/all.txt $O/all_old.txt; CF=old; mkdir -p $O/keep; cp -a $S/FWSW $O/keep/
    if PYTHONPATH=$B $PY -B $ZW/gen/py/fz_flat_v1.py $S $PAR $ZW/lib/src/FWSW $O/all.txt > $O/conv.log 2>&1; then CF=fast; else CF=conv_failed; cp -a $O/keep/FWSW $S/; cp $O/all_old.txt $O/all.txt; fi
    [ $CF = fast ] && ! grep -q '	OLD	' $O/conv.log && break; [ $FZ = 1 ] && { mkdir -p $O/first; mv $S/FWSW $O/first/; mkdir -p $S/FWSW; }
  done
fi
[ $grc = 0 ] && [[ ! $ID =~ ^LIB[0-9]*$ ]] && { $PY -I -B $(cd "$(dirname "$0")" && pwd)/split_ok_v1.py $S $ID $O/all.txt > $O/split.log 2>&1 || echo "SPLIT FAILED, the module T stays whole" >> $O/split.log; }
[ $grc = 0 ] || { echo "no texts, code $grc"; tail -n 3 $O/make.log $O/conv.log 2> /dev/null | cut -c1-300; exit 5; }
exit 0
