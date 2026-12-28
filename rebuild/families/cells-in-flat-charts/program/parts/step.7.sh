#!/bin/bash
# = task_zs_v4.sh for the chart (t, p, V), library FWSU): cwd = its own folder.
# Steps: flat_cell_v3e.py (kit zu/gen: certificates, kills, joins, union, cover), fz_flat_v1.py (cheap box checks), build script (an olean gets its name only after return code 0), RESULT.tsv, OWN.tsv, REC.tsv, res.tar.zst.
# ID = LIB: builds the library FWSU itself.  Kit: gcs/ZENV_v1 with ZPATCH_v28, gcs/ZS_v<n>/zs (library FWSE), the newest gcs/ZU_v<n>/zu (gen, lib).  Records of the trees: FWSU.UZ.<ID>.cell and, in the words of FWSE, FWSU.EX.<ID>.cell (module FWSU.UZ.X<ID>).
set -u; LQ=; ID=$1; PK=${2:--}; PAR=${3:-4}; TREE=${4:--}; export PLANE=${5:-}; [ -n "${6:-}" ] && export TOP=$6; R=${KROOT:-$KITS/gcs}; ZE=$R/ZENV_v1/zenv; ZS=$(ls -d $R/ZS_v*/zs | sort -V | tail -n 1); ZU=$(ls -d $R/ZU_v*/zu | sort -V | tail -n 1); B=$ZE/zpin; W=$PWD; E=$W/lean; S=$E/src; O=$W/o; PY=$PY3; t0=$(date +%s)
[ -n "${GEN:-}" ] && cp "$(cd "$(dirname "$0")" && pwd)/$GEN" $ZU/gen/py/   # another generator beside the one of the kit
export PYTHONDONTWRITEBYTECODE=1 PYTHONINTMAXSTRDIGITS=0 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 UTR=$ZE/tubes; mkdir -p $E/out/FWSU/UZ $S/FWSU $E/b $O; FR=$ZU/lib/xout:$ZS/lib/out:$ZS/lib/xout:$ZE/lean/out:$ZE/zpkit1:$ZE/front_grp_v1; grc=0; CF=-; BD=
lk() { for f in $ZU/lib/out/FWSU/*.olean; do ln -sfn $f $E/out/FWSU/; done; }
if [ "$ID" = LIB ]; then cp $ZU/lib/lib_list.txt $O/all.txt; FR=$FR:$ZE/c4u/out:$ZE/c4u/ext; for m in $(cut -f1 $O/all.txt); do p=${m//.//}; mkdir -p $S/$(dirname $p) $E/out/$(dirname $p); cp $ZU/lib/src/$p.lean $S/$p.lean; done; TREE=library
elif [[ $ID =~ ^LIB[0-9]+$ ]]; then lk; cp $ZU/lib/lib_list${ID#LIB}.txt $O/all.txt; FR=$FR:$ZE/c4u/out:$ZE/c4u/ext; for m in $(cut -f1 $O/all.txt); do p=${m//.//}; mkdir -p $S/$(dirname $p) $E/out/$(dirname $p); cp $ZU/lib/src/$p.lean $S/$p.lean; [ -e $E/out/$p.olean ] && { echo "$m stands in the library already"; exit 4; }; done; TREE=library
else
  lk; for FZ in ${FZSEQ:-1 2 0}; do   # 1: the converter makes the kill numbers (Lean checks them); 2: once more, the boxes that it left in the old form get theirs from the generator; 0: all boxes, when that is not enough
    FZOLD=$([ $FZ = 2 ] && echo $O/old_names.txt) FZFAST=$([ $FZ = 0 ] && echo 0 || echo 1) $PY -B $ZU/gen/py/${GEN:-flat_cell_v3e.py} $ID $PK $S $O $PAR > $O/make.log 2>&1; grc=$?;
    if [ $grc = 7 ] && [ -z "${RPD:-}" ] && [ -s $ZU/kit95/in/${TREE/\//_}.blist ]; then   # boxes that follow another zero: opened again and closed with the right one (repair_v1.py), then the generator once more
      RPD=1; cp $O/make.log $O/make_first.log; SEC=${SEC:-1800} $PY -B $ZU/kit95/$([ -s $ZU/kit95/repair_v2.py ] && echo repair_v2.py || echo repair_v1.py) $ZU/gen/py $PK $ZU/kit95/in/${TREE/\//_}.blist $O/rep $PAR > $O/repair.log 2>&1
      if [ -s $O/rep/cell.pkl ] && [ ! -e $O/rep/cell_open.pkl ]; then PK=$O/rep/cell.pkl; cp $PK $O/repaired.pkl; FZOLD=$([ $FZ = 2 ] && echo $O/old_names.txt) FZFAST=$([ $FZ = 0 ] && echo 0 || echo 1) $PY -B $ZU/gen/py/${GEN:-flat_cell_v3e.py} $ID $PK $S $O $PAR > $O/make.log 2>&1; grc=$?; fi
    fi
    [ $grc = 0 ] || break
    cp $O/build.txt $O/all.txt; cp $O/all.txt $O/all_old.txt; CF=old; mkdir -p $O/keep$FZ; cp -a $S/FWSU $O/keep$FZ/
    if PYTHONPATH=$B $PY -B $ZU/gen/py/fz_flat_v1.py $S $PAR $ZU/lib/src/FWSU $O/all.txt > $O/conv.log 2>&1; then CF=fast; else CF=conv_failed; cp -a $O/keep$FZ/FWSU $S/; cp $O/all_old.txt $O/all.txt; fi
    awk -F'\t' '$3 == "OLD" {print $2}' $O/conv.log > $O/old_now.txt; [ $FZ = 1 ] && cp $O/old_now.txt $O/old_names.txt
    # done when no box is in the old form without numbers: run 2 gives numbers to exactly the names of run 1
    { [ $CF = fast ] && { [ ! -s $O/old_now.txt ] || { [ $FZ = 2 ] && ! grep -vxFf $O/old_names.txt $O/old_now.txt | grep -q .; }; }; } && break
    [ $FZ = 0 ] || { mkdir -p $O/first$FZ; mv $S/FWSU $O/first$FZ/; mkdir -p $S/FWSU; }
  done
fi
[ $grc = 0 ] && [[ ! $ID =~ ^LIB[0-9]*$ ]] && { $PY -I -B $(cd "$(dirname "$0")" && pwd)/split_ok_v1.py $S $ID $O/all.txt > $O/split.log 2>&1 || echo "SPLIT FAILED, the module T stays whole" >> $O/split.log; }
[ $grc = 0 ] || { echo "no texts, code $grc"; tail -n 3 $O/make.log $O/conv.log 2> /dev/null | cut -c1-300; exit 5; }
exit 0
