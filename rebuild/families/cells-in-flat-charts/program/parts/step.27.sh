#!/bin/bash
# every one-zero box that the fast check does not take with the inner radius as given gets it anew out of the check, outer radius down to half where the number format needs it). Old header:
# the outer radii of the slopes of the unknowns r of a box with two zeros up to 100 times wider when its comparison fails; the finer grid of the comparisons after that, not before). Old header:
# turned one-zero boxes that the fast check takes with no inner radius are cut on their end boxes). Old header:
# boxes where the search had jumped to another zero are held anew, rehold_v2.py; after a failed second try the pair boxes of the failed comparisons get the widest tube that the check takes; inner radius of turned one-zero boxes out of the check). Old header:

# fit_cell_v4.py: pieces to one copy of the solution, wider tubes of boxes with two zeros, boxes with two zeros cut where their kill is just missed). Old header:
# from kit v14 (T) and v6 (S) on, parts with 800 definitions or more had got NO members. Old header:
# small boxes in the fast form, and a cell whose faces have no join is fitted (fit_cell_v1.py: pieces turned to one copy of the solution, wider outer tubes of boxes with two zeros) and written again. Old header:


# the definitions t0, t1, .. Old header:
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
  lk; LQ=q; PK0=$PK; H1=$(cd "$(dirname "$0")" && pwd); cp -r $ZW/gen $W/gen; cp $H1/flat_cellK_v1gk.py $H1/fwb1_onebox_fine2_v1.py $H1/fwb1_onebox_c31_v2.py $H1/fit_cell_v8.py $H1/rehold_v2.py $W/gen/py/
  . $H1/textstep_v8.sh; text_step $W/gen/py/flat_cellK_v1gk.py $W/gen/py/fz_flat_v2.py FWSE $ZW/lib/src/FWSE $W/gen/py   # the text: first try, fit_cell_v1.py when faces have no join, second try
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
HG=$(cd "$(dirname "$0")" && pwd); [ $grc = 0 ] && [ -s $S/FWSE/Gc$ID.lean ] && $PY -I -B $HG/split_gc_v1.py $S $ID $O/all.txt FWSE >> $O/split.log 2>&1   # the definitions of pieces and boxes in modules of their own, built beside each other
HD=$(cd "$(dirname "$0")" && pwd); [ $grc = 0 ] && [ -s $S/FWSE/UZ/Tq$ID.lean ] && $PY -I -B $HD/split_defs_v1.py $S $ID $O/all.txt FWSE >> $O/split.log 2>&1   # the definitions of the box tree in modules of their own, built beside each other
v=$S/FWSE/UZ/V$LQ$ID.lean; HK=$(cd "$(dirname "$0")" && pwd); if [ $grc = 0 ] && [ -s $v ] && $PY -I -B $HK/vfast_v1.py $v $HK $O/V_new.lean > $O/vfast.log 2>&1; then cp $v $O/V_old.lean; mv $O/V_new.lean $v; fi   # the last module: outside test in natural numbers
[ $grc = 0 ] || { echo "no texts, code $grc"; tail -n 3 $O/make.log $O/conv.log 2> /dev/null | cut -c1-300; exit 5; }
exit 0
