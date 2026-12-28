set -u; ID=$1; LV=$2; HALF=$3; PAR=${4:-1}; TREE=${5:--}; [ "$HALF" = - ] && HALF=
R=${KROOT:-$KITS/gcs}; ZE=$R/ZENV_v1/zenv; B=$ZE/zpin; W=$PWD; E=$W/lean; S=$E/src; O=$W/o; PY=$PY3; t0=$(date +%s)
export PYTHONDONTWRITEBYTECODE=1 PYTHONINTMAXSTRDIGITS=0 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 UTR=$ZE/tubes
mkdir -p $E/out $S/FWSG/UZ $S/FWSGU $E/b $O;  FR=$ZE/lean/out:$ZE/zpkit1:$ZE/front_grp_v1
gunzip -c $LV > $O/leaves.pkl || { echo "NO LEAVES $LV"; exit 3; }; LP=$O/leaves.pkl
G=fwb1_treeZ_v2.py; case $($PY -B -c "import pickle,sys; print(pickle.load(open(sys.argv[1],'rb'))['unk'])" $LP) in P|S*) G=fwb1_treeK_v2.py;; esac
urc=-; crc=-; stop=; CF=-
$PY -B $B/$G $LP $ID $S $O $PAR > $O/make.log 2>&1 || stop=SOURCES
CH=$(cat $O/chart.txt 2>/dev/null); CHS=none   # chart modules built once for all trees (store ZCH_*: oleans and sources): the same file in every tree; a chart that the store lacks, or whose source differs, is built here and named NEWCHART in RESULT.tsv
if [ -z "$stop" ] && [ -n "$CH" ]; then CHS=store; for x in "" J J_ok K; do f=$(ls $R/ZCH_*/FWSG/$CH$x.olean 2>/dev/null | head -n 1); s=${f%.olean}.lean; if [ -n "$f" ] && cmp -s $s $S/FWSG/$CH$x.lean; then cp -p --remove-destination $f $E/out/FWSG/$CH$x.olean; elif [ -e $S/FWSG/$CH$x.lean ]; then CHS=NEWCHART; fi; done; [ $CHS = NEWCHART ] && for x in "" J J_ok K; do [ -e $E/out/FWSG/$CH$x.olean ] && [ ! -L $E/out/FWSG/$CH$x.olean ] && mv $E/out/FWSG/$CH$x.olean $O/unused_$CH$x.olean; done; fi
if [ -z "$stop" ]; then L=$O/list.txt; : > $L; X=$O/EXTRA.tsv
  $PY -B $B/fwb1_union_v4.py $ID $O/PIECES.tsv $O/JOINS.tsv $S $L $X > $O/union.log 2>&1; urc=$?
  if [ $urc = 3 ]; then NC=$(ls $E/NOCHAIN_$ID.tsv $S/../NOCHAIN_$ID.tsv $O/NOCHAIN_$ID.tsv 2>/dev/null | head -n 1); $PY -B $B/fwb1_extraZ_v2.py $ID $O/cells.pkl $NC $S $X $L >> $O/union.log 2>&1; FINAL=1 $PY -B $B/fwb1_union_v4.py $ID $O/PIECES.tsv $O/JOINS.tsv $S $L $X >> $O/union.log 2>&1; urc=$?; fi
  cat $O/build.txt $L > $O/all.txt; cp $O/all.txt $O/all_old.txt; CF=old
  if [ "${FZ:-1}" = 1 ] && [ -s $B/fz_conv_v3.py ] && true; then if $PY -B $B/fz_conv_v3.py $S $PAR $O/all.txt > $O/conv.log 2>&1; then CF=FZLv3; else for f in $E/unmerged_fz/*.lean; do [ -s "$f" ] || continue; m=$(basename $f .lean); mv $f $S/${m//.//}.lean; done; cp $O/all_old.txt $O/all.txt; echo "CONVERTER FAILED, old form" >> $O/conv.log; CF=conv_failed; fi; fi   # one check per box, about a third of the time
  :
  LC=$O/list_cov.txt; : > $LC.tmp; F=; [ -s $X ] && F=1
  [ -s $O/ADDR_$ID.tsv ] || FINAL=$F $PY -B $B/fwb1_union_v4.py $ID $O/PIECES.tsv $O/JOINS.tsv $S $LC.tmp $X > $O/union_addr.log 2>&1; : > $LC
  sed "s/dep >= 14/dep >= 40/" $B/fwb1_cover_v2.py > $O/cover_40.py; env ${HALF:+HALF=$HALF} $PY -B $O/cover_40.py $LP $ID $O $S $LC > $O/cover.log 2>&1; crc=$?
  :; fi
[ "${rc:-${urc:-0}}" = 0 ] && [ "${crc:-0}" = 0 ] && [ -z "${stop:-}" ] || { echo "no texts, code ${rc:-} ${urc:-} ${crc:-} ${stop:-}"; tail -n 3 $O/make.log $O/conv.log $O/union.log $O/cover.log 2> /dev/null | cut -c1-300; exit 5; }
exit 0
