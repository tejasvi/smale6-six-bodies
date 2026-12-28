#!/bin/bash
# charts T(i;j,k) with j and k exchanged (T021 ..): module FWSW.CFSw (extra/, twelve more orders of the four bodies, data only) is linked in and imported by every text that names the chart; it goes into the result archive. Old header:
# fit_cell_v9.py: single slopes of a box with two zeros wider also for q1, q2, q3, one by one, up to 300 times: at T(0;1,2) the slope of q3 was too thin in every failed comparison of c103/bandG) and a generator that makes the small boxes without rounds in step (a face starts when its two end boxes are free) and asks for chains on all lanes. Old header:
# rehold_v3.py: an end box that holds one zero twice and lacks another gets the zero that its neighbours have). Old header:
# every one-zero box that the fast check does not take with the inner radius as given gets it anew out of the check, outer radius down to half where the number format needs it). Old header:
# the outer radii of the slopes of the unknowns r of a box with two zeros up to 100 times wider when its comparison fails; the finer grid of the comparisons after that, not before). Old header:
# turned one-zero boxes that the fast check takes with no inner radius are cut on their end boxes). Old header:
# boxes where the search had jumped to another zero are held anew, rehold_v2.py; after a failed second try the pair boxes of the failed comparisons get the widest tube that the check takes; inner radius of turned one-zero boxes out of the check). Old header:

# fit_cell_v4.py: pieces to one copy of the solution, wider tubes of boxes with two zeros, boxes with two zeros cut where their kill is just missed); member program goes on mass by mass when one mass stops it. Old header:
# from kit v14 (T) and v6 (S) on, parts with 800 definitions or more had got NO members. Old header:
# a cell whose faces have no join is fitted (fit_cell_v1.py: pieces turned to one copy of the solution, wider outer tubes of boxes with two zeros) and written again. Old header:

# 1 to 13 minutes become about half a minute. Old header:
# the definitions t0, t1, .. the tree module takes 20 s in place of 2 to 13 minutes. Old header:
# the last module (cover test) gets the outside test in natural numbers with only the walls that decide a box (vfast_v1.py, block_FWSW.lean: lemma outF_outM; statements cov and cell unchanged; 15 s in place of 20 to 60 minutes); its old text once more if it does not pass. Old header:
# also for the members step (exported). Old header:
# code 8 REGION NOT EXCLUDED cured). v9 header:
# task_zw_v9.sh (= v8 and: when the fast converter leaves a held box (Hp, Ho, Hq, Ht) in the old form, the generator runs once more with exact kill numbers (FZFAST=0); before, such a box had no numbers and its module ended with 'decide .. is false' and 30 to 50 GB; = v6 with flat_cellK_v4h2.py (exact kill value, the maker's extra polynomial where degree 4 is too coarse); v6 = v5 with flat_cellK_v3.py and pack ZW_v5 (library part 5: FWSW.TurnV1, InsT): boxes whose unknowns come with another cube root of d_l^2 are joined; v5 = v4 with the generators flat_cell_v3f.py and flat_cellK_v2.py of pack ZW_v4 (exact root box of the cover); v4 = v3 and: the check of the box tree is cut into parts by split_ok_v1.py (the union module of a cell above 2,500 boxes was killed for memory); v3 = v2 and: boxes with one AND two zeros, a list of zeros) goes through flat_cellK_v1.py and fz_flat_v2.py, record FWSW.UZ.q<ID>.cell, members with fwz_gen_wL.py): cwd = its own folder.

# ID = LIB: builds the library FWSW itself (15 modules) with the same signs; LIB<n>: the modules of lib_list<n>.txt over the library of the kit.  Kit: gcs/ZENV_v1 (with ZPATCH_v28 over it, setup_cell_v1.sh) and the newest gcs/ZW_v<n>/zw (gen, lib).
set -u; LQ=; ID=$1; PK=${2:--}; PAR=${3:-4}; TREE=${4:--}; R=${KROOT:-$KITS/gcs}; ZE=$R/ZENV_v1/zenv; ZW=$(ls -d $R/ZW_v*/zw | sort -V | tail -n 1); B=$ZE/zpin; W=$PWD; E=$W/lean; S=$E/src; O=$W/o; PY=$PY3; t0=$(date +%s)
export PYTHONDONTWRITEBYTECODE=1 PYTHONINTMAXSTRDIGITS=0 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 UTR=$ZE/tubes; mkdir -p $E/out/FWSW/UZ $S/FWSW $E/b $O; FR=$ZE/lean/out:$ZE/zpkit1:$ZE/front_grp_v1; grc=0; CF=-; BD=
H0=$(cd "$(dirname "$0")" && pwd); GP=$W/gen; cp -a $ZW/gen $GP; cp -p $H0/gen/py/*.py $GP/py/   # the generators of the kit folder go before those of the pack
lk() { for f in $ZW/lib/out/FWSW/*.olean; do ln -sfn $f $E/out/FWSW/; done; }
if [ "$ID" = LIB ]; then cp $ZW/lib/lib_list.txt $O/all.txt; for m in $(cut -f1 $O/all.txt); do cp $ZW/lib/src/FWSW/${m#FWSW.}.lean $S/FWSW/; done; TREE=library
elif [[ $ID =~ ^LIB[0-9]+$ ]]; then lk; cp $ZW/lib/lib_list${ID#LIB}.txt $O/all.txt; FR=$FR:$ZE/c4u/out:$ZE/c4u/ext; for m in $(cut -f1 $O/all.txt); do cp $ZW/lib/src/FWSW/${m#FWSW.}.lean $S/FWSW/; [ -L $E/out/FWSW/${m#FWSW.}.olean ] && { echo "$m stands in the library already"; exit 4; }; done; TREE=library
elif [[ $PK == *.gz ]]; then
  lk; LQ=q; PK0=$PK
  . $H0/textstep_v13k.sh; text_step $GP/py/flat_cellK_v5c.py $GP/py/fz_flat_v2.py FWSW $ZW/lib/src/FWSW $GP/py   # the text: first try, fit_cell_v1.py when faces have no join, second try
else
  lk
  for FZ in 1 0; do   # FZFAST=1: the converter makes the kill numbers (Lean checks them); once more with FZFAST=0 when it leaves a box in the old form or stops
    FZFAST=$FZ $PY -B $GP/py/flat_cell_v3f.py $ID $PK $S $O $PAR > $O/make.log 2>&1; grc=$?; [ $grc = 0 ] || break
    cp $O/build.txt $O/all.txt; cp $O/all.txt $O/all_old.txt; CF=old; mkdir -p $O/keep; cp -a $S/FWSW $O/keep/
    if PYTHONPATH=$B $PY -B $GP/py/fz_flat_v1.py $S $PAR $ZW/lib/src/FWSW $O/all.txt > $O/conv.log 2>&1; then CF=fast; else CF=conv_failed; cp -a $O/keep/FWSW $S/; cp $O/all_old.txt $O/all.txt; fi
    [ $CF = fast ] && ! grep -q '	OLD	' $O/conv.log && break; [ $FZ = 1 ] && { mkdir -p $O/first; mv $S/FWSW $O/first/; mkdir -p $S/FWSW; }
  done
fi
[ $grc = 0 ] && [[ ! $ID =~ ^LIB[0-9]*$ ]] && { $PY -I -B $(cd "$(dirname "$0")" && pwd)/split_ok_v1.py $S $ID $O/all.txt > $O/split.log 2>&1 || echo "SPLIT FAILED, the module T stays whole" >> $O/split.log; }
HG=$(cd "$(dirname "$0")" && pwd); [ $grc = 0 ] && [ -s $S/FWSW/Gc$ID.lean ] && $PY -I -B $HG/split_gc_v1.py $S $ID $O/all.txt FWSW >> $O/split.log 2>&1   # the definitions of pieces and boxes in modules of their own, built beside each other
HD=$(cd "$(dirname "$0")" && pwd); [ $grc = 0 ] && [ -s $S/FWSW/UZ/Tq$ID.lean ] && $PY -I -B $HD/split_defs_v1.py $S $ID $O/all.txt FWSW >> $O/split.log 2>&1   # the definitions of the box tree in modules of their own, built beside each other
v=$S/FWSW/UZ/V$LQ$ID.lean; HK=$(cd "$(dirname "$0")" && pwd); if [ $grc = 0 ] && [ -s $v ] && $PY -I -B $HK/vfast_v1.py $v $HK $O/V_new.lean > $O/vfast.log 2>&1; then cp $v $O/V_old.lean; mv $O/V_new.lean $v; fi   # the last module: outside test in natural numbers
CHX=$(cat $O/chart.txt 2> /dev/null); H26=$(cd "$(dirname "$0")" && pwd); if [ $grc = 0 ] && [[ $CHX =~ ^T[0-3][0-3][0-3]$ ]] && ! grep -q "def FWSW.$CHX.C " $ZW/lib/src/FWSW/CFS.lean; then cp --remove-destination $H26/extra/out/CFSw.olean $E/out/FWSW/; cp $H26/extra/FWSW/CFSw.lean $S/FWSW/; for f in $(grep -rl --include="*.lean" "$CHX" $S/FWSW); do [ $(basename $f) = CFSw.lean ] && continue; awk "FNR == 1 {print \"import FWSW.CFSw\"} {print}" $f > $f.n && mv $f.n $f; done; echo "chart $CHX: import FWSW.CFSw added" >> $O/split.log; fi
[ $grc = 0 ] || { echo "no texts, code $grc"; tail -n 3 $O/make.log $O/conv.log 2> /dev/null | cut -c1-300; exit 5; }
exit 0
