#!/bin/bash
# the inner radii made anew from the rows that Lean uses) :: the small boxes between groups of zeros over the kit of degree 2 (FWSW.BoxS1 of the pack ZW3_v3, rounding floor 28 times lower: a box that Lean refuses in the fast form gets the old one :: ID CELL.pkl.gz PAR TREE LPAR) = task_zw_v11.sh and: boxes with THREE zeros (generator flat_cellK_v6.py, flat_tri_v1.py; charts FWSW.CFT<J> and library FWT3W from the pack gcs/ZW3_v<n>); the tubes of the boxes with two and three zeros are widened first (widen_cell_v4.py), the file as it came is taken when that does not pass; the light certificates Lt run LPAR at a time (20 GB each, 6 to 11 of its own) :: vfast_v1.py, block_FWSW.lean; statements cov and cell unchanged), its old text once more if it does not pass. Old header:
# task_zw_v10.sh (= v9 with flat_cellK_v5.py: task_zw_v9.sh (= v8 and: when the fast converter leaves a held box (Hp, Ho, Hq, Ht) in the old form, the generator runs once more with exact kill numbers (FZFAST=0); before, such a box had no numbers and its module ended with 'decide .. is false' and 30 to 50 GB; = v6 with flat_cellK_v5.py (exact kill value, the maker's extra polynomial where degree 4 is too coarse); v6 = v5 with flat_cellK_v3.py and pack ZW_v5 (library part 5: FWSW.TurnV1, InsT): boxes whose unknowns come with another cube root of d_l^2 are joined; v5 = v4 with the generators flat_cell_v3f.py and flat_cellK_v2.py of pack ZW_v4 (exact root box of the cover); v4 = v3 and: the check of the box tree is cut into parts by split_ok_v1.py (the union module of a cell above 2,500 boxes was killed for memory); v3 = v2 and: boxes with one AND two zeros, a list of zeros) goes through flat_cellK_v1.py and fz_flat_v2.py, record FWSW.UZ.q<ID>.cell, members with fwz_gen_wL.py): cwd = its own folder.

# ID = LIB: builds the library FWSW itself (15 modules) with the same signs; LIB<n>: the modules of lib_list<n>.txt over the library of the kit.  Kit: gcs/ZENV_v1 (with ZPATCH_v28 over it, setup_cell_v1.sh) and the newest gcs/ZW_v<n>/zw (gen, lib).
set -u; LQ=; ID=$1; PK=${2:--}; PAR=${3:-4}; TREE=${4:--}; LPAR=${5:-$(( (PAR + 2) / 3 ))}; R=${KROOT:-$KITS/gcs}; Z3=$(ls -d $R/ZW3_v*/zw3 | sort -V | tail -n 1); ZE=$R/ZENV_v1/zenv; ZW=$(ls -d $R/ZW_v*/zw | sort -V | tail -n 1); B=$ZE/zpin; W=$PWD; E=$W/lean; S=$E/src; O=$W/o; PY=$PY3; t0=$(date +%s)
export PYTHONDONTWRITEBYTECODE=1 PYTHONINTMAXSTRDIGITS=0 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 UTR=$ZE/tubes; mkdir -p $E/out/FWSW/UZ $S/FWSW $E/b $O; FR=$ZE/lean/out:$ZE/zpkit1:$ZE/front_grp_v1; grc=0; CF=-; BD=$(cd "$(dirname "$0")" && pwd)/stand_in.sh
H0=$(cd "$(dirname "$0")" && pwd); GP=$W/gen; cp -a $ZW/gen $GP; cp -p $H0/gen/py/*.py $GP/py/   # the generators of the kit folder go before those of the pack
lk() { mkdir -p $E/out/FWT3W; for f in $ZW/lib/out/FWSW/*.olean $Z3/lib/out/FWSW/*.olean; do ln -sfn $f $E/out/FWSW/; done; for f in $Z3/lib/out/FWT3W/*.olean; do ln -sfn $f $E/out/FWT3W/; done; [ -d $Z3/lib/out/FZT3W ] && { mkdir -p $E/out/FZT3W; for f in $Z3/lib/out/FZT3W/*.olean; do ln -sfn $f $E/out/FZT3W/; done; }; }
if [ "$ID" = LIB ]; then cp $ZW/lib/lib_list.txt $O/all.txt; for m in $(cut -f1 $O/all.txt); do cp $ZW/lib/src/FWSW/${m#FWSW.}.lean $S/FWSW/; done; TREE=library
elif [[ $ID =~ ^LIB[0-9]+$ ]]; then lk; cp $ZW/lib/lib_list${ID#LIB}.txt $O/all.txt; FR=$FR:$ZE/c4u/out:$ZE/c4u/ext; for m in $(cut -f1 $O/all.txt); do cp $ZW/lib/src/FWSW/${m#FWSW.}.lean $S/FWSW/; [ -L $E/out/FWSW/${m#FWSW.}.olean ] && { echo "$m stands in the library already"; exit 4; }; done; TREE=library
elif [[ $PK == *.gz ]]; then
  lk; LQ=q; export FWZPIN=$B TMPDIR=$W/tmp; mkdir -p $W/tmp; PK0=$PK; [ "${WIDEN:-1}" = 1 ] && { PYTHONPATH=$B $PY -B $GP/py/widen_cell_f5.py $PK $O/cell_w.pkl.gz $PAR > $O/widen.log 2>&1; [ -s $O/cell_w.pkl.gz ] && PK=$O/cell_w.pkl.gz; }
  gen() { FZFAST=$1 PYTHONPATH=$B $PY -B $GP/py/flat_cellK_v11.py $ID $S $O $PAR $PK > $O/make.log 2>&1; grc=$?; }
  gen 1; if [ $grc != 0 ] && [ $PK != $PK0 ]; then cp $O/make.log $O/make_w.log; mkdir -p $O/wide; mv $S/FWSW $O/wide/; mkdir -p $S/FWSW; PK=$PK0; gen 1; fi
  for FZ in 1 0; do
    [ $FZ = 1 ] || gen $FZ; [ $grc = 0 ] || break
    cp $O/build_cell.txt $O/all.txt; PYTHONPATH=$B $PY -B $GP/py/fz_flat_v3.py $S $PAR $ZW/lib/src/FWSW $O/all.txt > $O/conv.log 2>&1 && CF=fast || { CF=conv_failed; grc=9; }; awk '{print $2}' $O/SUMMARY_cell.txt > $O/tree.txt
    [ $CF = fast ] && ! grep -q '^FWSW\.H[opqt][^	]*	[^	]*	OLD' $O/conv.log && break; [ $FZ = 1 ] && { grc=0; CF=-; cp $O/conv.log $O/conv_first.log; mkdir -p $O/first; mv $S/FWSW $O/first/; mkdir -p $S/FWSW; [ -d $E/unmerged_fz ] && mv $E/unmerged_fz $E/unmerged_fz_first; }
  done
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
v=$S/FWSW/UZ/V$LQ$ID.lean; HK=$(cd "$(dirname "$0")" && pwd); if [ $grc = 0 ] && [ -s $v ] && $PY -I -B $HK/vfast_v1.py $v $HK $O/V_new.lean > $O/vfast.log 2>&1; then cp $v $O/V_old.lean; mv $O/V_new.lean $v; fi   # the last module:
if [ $grc = 0 ] && awk 'NF >= 2 && $1 ~ /^FWSW\.[LH]t/' $O/all.txt > $O/tri.txt && [ -s $O/tri.txt ]; then   # the boxes with three zeros first, LPAR at a time
  LP=$LPAR; if [ "${TCONV:-1}" = 1 ] && true; then cp $O/all.txt $O/all_before_tri.txt; cp $O/tri.txt $O/tri_old.txt; if PYTHONPATH=$B $PY -B $GP/py/tri_conv_flat_v1.py $S $PAR $Z3/lib/src/FWSW $O/all.txt > $O/conv_tri.log 2>&1; then awk 'NF >= 2 && $1 ~ /^FWSW\.[LH]t/' $O/all.txt > $O/tri.txt; grep -q '	OLD' $O/conv_tri.log || LP=$LPAR; else echo 'CONVERTER OF THREE ZEROS FAILED, old form' >> $O/conv_tri.log; for f in $E/unmerged_tri/*.lean; do [ -s "$f" ] || continue; m=$(basename $f .lean); mv $f $S/${m//.//}.lean; done; cp $O/all_before_tri.txt $O/all.txt; cp $O/tri_old.txt $O/tri.txt; fi; fi
  bash $BD $O/tri.txt z $LP $E $FR > $O/build_tri.log 2>&1; : > $O/tri_back.txt
  for m in $(awk 'NF >= 2 && $1 ~ /^FWSW\.Ht/ {print $1}' $O/tri.txt); do [ -s $E/out/${m//./\/}.olean ] && continue; q=${m/#FWSW.H/FWSW.L}; [ -s $E/unmerged_tri/$m.lean ] && [ -s $E/unmerged_tri/$q.lean ] || continue; cp $E/unmerged_tri/$m.lean $S/${m//./\/}.lean; cp $E/unmerged_tri/$q.lean $S/${q//./\/}.lean; mv $E/b/logs/$m.log $E/b/logs/$m.log.refused; printf '%s\t4\n%s\t11\n' $q $m >> $O/tri_back.txt; done   # refused in the fast form: the old one
  [ -s $O/tri_back.txt ] && { awk '$2 == 4' $O/tri_back.txt >> $O/all.txt; awk -F'\t' '$3 != "rc=0"' $E/b/rc_z.tsv >> $E/b/rc_z_refused.tsv; awk -F'\t' '$3 == "rc=0"' $E/b/rc_z.tsv > $E/b/.rc_ok; mv $E/b/.rc_ok $E/b/rc_z.tsv; bash $BD $O/tri_back.txt z $LPAR $E $FR > $O/build_tri_back.log 2>&1; }
fi
[ $grc = 0 ] || { echo "no texts, code $grc"; tail -n 3 $O/make.log $O/conv.log 2> /dev/null | cut -c1-300; exit 5; }
exit 0
