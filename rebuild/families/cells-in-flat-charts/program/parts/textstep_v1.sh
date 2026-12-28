# sourced by the task scripts of the flat charts): text_step GEN CONV LIB CHARTDIR HERE = the Lean text of a whole cell from its cell file. Uses ID S O E PAR PK B PY; sets grc (code of the generator), CF, FIT (words for the result row).
# Before the 1st try, for cells with boxes with two zeros: fit_cell_v1.py (see below).  1st try: small boxes with wider tubes (fwb1_onebox_c31_v1.py), no search on the finer grid (NOWIDE=1), kill numbers by the converter (FZFAST=1).
# When faces have no join (code 3) or the converter leaves a held box in the slow form and the cell was not fitted yet: fit_cell_v1.py (all pieces to one copy of the solution by the symmetry s, r -> w s, w r; wider outer tubes for boxes with two zeros), then 2nd try with the finer grid; 3rd try with the small boxes as thin as they can be (fwb1_onebox_fine2_v1.py); last with exact kill numbers.
# Every try is a new text; Lean checks the last one in full.  The statement of the cell (region, list of zeros, closed cell) does not depend on any of this.
text_step() {
  local G=$1 C=$2 L=$3 D=$4 H=$5 n=0 obx=fwb1_onebox_c31_v1; FIT=-; CF=-
  ts_run() { FZFAST=$1 NOWIDE=$2 ONEBOX=$3 PYTHONPATH=$B $PY -B $G $ID $S $O $PAR $PK > $O/make.log 2>&1; grc=$?; CF=-; [ $grc = 0 ] || return 0
    cp $O/build_cell.txt $O/all.txt; if PYTHONPATH=$B $PY -B $C $S $PAR $D $O/all.txt > $O/conv.log 2>&1; then CF=fast; else CF=conv_failed; grc=9; fi; awk '{print $2}' $O/SUMMARY_cell.txt > $O/tree.txt; return 0; }
  ts_good() { [ $grc = 0 ] && [ $CF = fast ] && ! grep -q "^$L\\.H[opqt][^	]*	[^	]*	OLD" $O/conv.log; }
  ts_aside() { n=$((n + 1)); mkdir -p $O/try$n; cp $O/make.log $O/make_try$n.log; [ -s $O/conv.log ] && mv $O/conv.log $O/conv_try$n.log; mv $S/$L $O/try$n/; mkdir -p $S/$L; [ -d $E/unmerged_fz ] && mv $E/unmerged_fz $E/unmerged_fz_try$n; return 0; }
  ts_fit() {   # FITFIRST: fit_cell_v1.py on the file in use; a new file is taken when it wrote one
    mkdir -p $O/fit/src; FITFIRST=$1 PYTHONPATH=$B $PY -B $H/fit_cell_v1.py $G $ID $O/fit/src $O/fit $PAR $PK $O/fit/cell.pkl.gz $D >> $O/fit.log 2>&1 || return 0
    if [ -s $O/fit/cell.pkl.gz ] && [ -s $O/fit/FIT.tsv ]; then PK=$O/fit/cell.pkl.gz; cp $O/fit/FIT.tsv $O/FIT.tsv; FIT="$(awk -F'\t' '!/^#/ {if ($3 > 0) a++; if ($4 > 1) b++} END {print "turned " a + 0 " widened " b + 0}' $O/FIT.tsv)"; fi; return 0; }
  ts_fit 1; ts_run 1 1 $obx; ts_good && return 0
  case $grc in 0|3|9) ;; *) return 0;; esac   # 4 nothing usable, 5 and 6 a box without a kill, 7 the list, 8 the region: no cure here
  ts_aside; [ "$FIT" = - ] && ts_fit 0
  ts_run 1 0 $obx; ts_good && return 0
  if [ $grc = 3 ]; then ts_aside; obx=fwb1_onebox_fine2_v1; ts_run 1 0 $obx; ts_good && return 0; fi
  [ $grc = 0 ] || [ $grc = 9 ] || return 0
  ts_aside; ts_run 0 0 $obx; return 0
}
