# up to three rounds of forced cuts (ts_cut) as the first cure of failed comparisons. Header of v12: # textstep_v12.sh (= v11 with fit_cell_v10.py: the need of every tube measured) (= v9 with FITTED=file: = v8 with rehold_v3.py (end boxes that hold one zero twice); v8 = v7 with fit_cell_v10.py; v7 = v6 with the finer grid after the wider tubes, not before; sourced by the task scripts of the flat charts): text_step GEN CONV LIB CHARTDIR HERE = the Lean text of a whole cell from its cell file. Uses ID S O E PAR PK B PY; sets grc (code of the generator), CF, FIT (words for the result row).
# Before the 1st try, for cells with boxes with two zeros: fit_cell_v10.py (see below).  1st try: small boxes with the widest tubes that fit (fwb1_onebox_c31_v2.py), no search on the finer grid (NOWIDE=1), kill numbers by the converter (FZFAST=1).
# Order of the tries, each on the newest file: (1) as fitted; (2) code 3 with "faces with other lists": rehold_v3.py (the zero of the neighbours held anew in boxes where the search had jumped), fit again; a cell that was not fitted yet: fit_cell_v10.py (one copy of the solution by the symmetry s, r -> w s, w r; wider tubes; halves);
# (3) code 3: the pair boxes of the failed comparisons as wide as the check takes them; (4) code 3: finer grid; (5) both once more; last with exact kill numbers when a held box stays in the slow form.
# Every try is a new text; Lean checks the last one in full.  The statement of the cell (region, list of zeros, closed cell) does not depend on any of this.
text_step() {
  local G=$1 C=$2 L=$3 D=$4 H=$5 n=0 obx=fwb1_onebox_c31_v2 REH=0 ol=0; FIT=-; CF=-
  ts_run() { FZFAST=$1 NOWIDE=$2 ONEBOX=$3 PYTHONPATH=$B $PY -B $G $ID $S $O $PAR $PK > $O/make.log 2>&1; grc=$?; CF=-; [ $grc = 0 ] || return 0
    cp $O/build_cell.txt $O/all.txt; if PYTHONPATH=$B $PY -B $C $S $PAR $D $O/all.txt > $O/conv.log 2>&1; then CF=fast; else CF=conv_failed; grc=9; fi; awk '{print $2}' $O/SUMMARY_cell.txt > $O/tree.txt; return 0; }
  ts_good() { [ $grc = 0 ] && [ $CF = fast ] && ! grep -q "^$L\\.H[opqt][^	]*	[^	]*	OLD" $O/conv.log; }
  ts_aside() { n=$((n + 1)); mkdir -p $O/try$n; cp $O/make.log $O/make_try$n.log; [ -s $O/conv.log ] && mv $O/conv.log $O/conv_try$n.log; mv $S/$L $O/try$n/; mkdir -p $S/$L; [ -d $E/unmerged_fz ] && mv $E/unmerged_fz $E/unmerged_fz_try$n; return 0; }
  ts_fit() {   # FITFIRST: fit_cell_v10.py on the file in use; a new file is taken when it wrote one
    mkdir -p $O/fit/src; FITFIRST=$1 PYTHONPATH=$B $PY -B $H/fit_cell_v10.py $G $ID $O/fit/src $O/fit $PAR $PK $O/fit/cell.pkl.gz $D >> $O/fit.log 2>&1 || return 0
    if [ -s $O/fit/cell.pkl.gz ] && [ -s $O/fit/FIT.tsv ]; then PK=$O/fit/cell.pkl.gz; cp $O/fit/FIT.tsv $O/FIT.tsv; FIT="$(awk -F'\t' '!/^#/ {if ($5 ~ /new inner radius/) {e++; next} if ($3 == "cut") {c++; next} if ($3 > 0) a++; if ($4 > 1 || $5 ~ /slopes/) b++} END {print "turned " a + 0 " widened " b + 0 " cut " c + 0 " new radius " e + 0}' $O/FIT.tsv)"; fi; return 0; }
  ts_rehold() {   # boxes where the search had jumped to another zero (faces with other lists that no turn cures): rehold_v3.py, round by round, until it finds nothing more
    local r; for r in 1 2 3; do mkdir -p $O/reh$r/src; ONEBOX=$obx PYTHONPATH=$B $PY -B $H/rehold_v3.py $G $ID $O/reh$r/src $O/reh$r $PAR $PK $O/reh$r/cell.pkl.gz >> $O/rehold.log 2>&1 || break
      [ -s $O/reh$r/cell.pkl.gz ] || break; PK=$O/reh$r/cell.pkl.gz; REH=$((REH + $(awk '!/^#/ {n++} END {print n + 0}' $O/reh$r/REHOLD.tsv))); done; return 0; }
  ts_wid() {   # the pair boxes of the failed comparisons (NOJOIN.tsv of the last try) get the widest tube that the check takes
    [ -s $O/NOJOIN.tsv ] || return 1; cp $O/NOJOIN.tsv $O/NOJOIN_try$((n + 1)).tsv; ts_aside; mkdir -p $O/fit2/src
    FAILED=$O/NOJOIN_try$n.tsv PYTHONPATH=$B $PY -B $H/fit_cell_v10.py $G $ID $O/fit2/src $O/fit2 $PAR $PK $O/fit2/cell.pkl.gz $D >> $O/fit2.log 2>&1
    [ -s $O/fit2/cell.pkl.gz ] && [ -s $O/fit2/FIT.tsv ] || return 1
    PK=$O/fit2/cell.pkl.gz; cp $O/fit2/FIT.tsv $O/FIT2.tsv; FIT="$FIT again $(awk -F'\t' '!/^#/ {n++} END {print n + 0}' $O/FIT2.tsv)"; return 0; }
  ts_cut() {   # the boxes with two zeros of the failed comparisons in eight parts (fit_cut_v1.py), then their tubes by measured need (fit_cell_v10.py, NEEDONLY=1), then the generator once more
    [ -s $O/NOJOIN.tsv ] || return 1; cp $O/NOJOIN.tsv $O/NOJOIN_try$((n + 1)).tsv; ts_aside; cu=$((cu + 1)); mkdir -p $O/cut$cu/src $O/cut$cu/f/src
    FORCECUT=$O/NOJOIN_try$n.tsv PYTHONPATH=$B $PY -B $H/fit_cut_v2.py $G $ID $O/cut$cu/src $O/cut$cu $PAR $PK $O/cut$cu/cell.pkl.gz $D >> $O/cut.log 2>&1
    [ -s $O/cut$cu/cell.pkl.gz ] || return 1; PK=$O/cut$cu/cell.pkl.gz; FIT="$FIT cut$cu $(awk -F'\t' '!/^#/ {n++; c += $4} END {print n + 0 " in " c + 0}' $O/cut$cu/FIT.tsv)"
    NEEDONLY=1 PYTHONPATH=$B $PY -B $H/fit_cell_v10.py $G $ID $O/cut$cu/f/src $O/cut$cu/f $PAR $PK $O/cut$cu/f/cell.pkl.gz $D >> $O/cut.log 2>&1
    [ -s $O/cut$cu/f/cell.pkl.gz ] && PK=$O/cut$cu/f/cell.pkl.gz; return 0; }
  ts_goes() { case $grc in 0|3|9) return 0;; esac; return 1; }   # 4 nothing usable, 5 and 6 a box without a kill, 7 the list, 8 the region: no cure here
  if [ -n "${FITTED:-}" ] && [ -s "${FITTED:-}" ]; then PK=$FITTED; [ -s ${FITTED%/*}/FIT.tsv ] && cp ${FITTED%/*}/FIT.tsv $O/FIT.tsv; FIT="fitted before"; else ts_fit 1; fi; ts_run 1 1 $obx; ts_good && return 0; ts_goes || return 0
  ol=$(awk '/faces with other lists/ {match($0, /faces with other lists [0-9]+/); x = substr($0, RSTART + 23, RLENGTH - 23)} END {print x + 0}' $O/make.log)
  if [ $grc = 3 ] && [ "$ol" -gt 0 ]; then ts_aside; ts_rehold; if [ "$REH" -gt 0 ]; then ts_fit 0; FIT="$FIT reheld $REH"; ts_run 1 1 $obx; ts_good && return 0; ts_goes || return 0; fi; fi
  if [ "$FIT" = - ]; then ts_aside; ts_fit 0; if [ "$FIT" != - ]; then ts_run 1 1 $obx; ts_good && return 0; ts_goes || return 0; fi; fi
  local cu=0; for r_ in 1 2 3; do [ $grc = 3 ] && [ "$(wc -l < $O/NOJOIN.tsv 2>/dev/null || echo 0)" -le ${CUTMAX:-1500} ] && ts_cut || break; ts_run 1 1 $obx; ts_good && return 0; ts_goes || return 0; done
  if [ $grc = 3 ] && ts_wid; then ts_run 1 1 $obx; ts_good && return 0; ts_goes || return 0; fi
  if [ $grc = 3 ]; then ts_aside; ts_run 1 0 $obx; ts_good && return 0; ts_goes || return 0; fi   # the finer grid last: ten minutes for a large part, and it closed 2 of 45 faces where the wider tubes close all
  if [ $grc = 3 ] && ts_wid; then ts_run 1 0 $obx; ts_good && return 0; fi
  [ $grc = 0 ] || [ $grc = 9 ] || return 0
  ts_aside; ts_run 0 0 $obx; return 0
}
