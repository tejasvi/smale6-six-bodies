set -u; ID=$1; CF=$2; HALF=$3; PAR=${4:-1}; TREE=${5:--}; [ "$HALF" = - ] && HALF=; SKF=${SKIPLIST:-$(cd "$(dirname "$0")" && pwd)/SKIP.txt}; [ -n "$SKF" ] && [ -s "$SKF" ] && grep -qxF "$ID" "$SKF" && { printf '%s\t%s\tSKIPPED\tnamed in the skip list\n' "$ID" "$TREE" > RESULT.tsv; tar -cf - RESULT.tsv | zstd -q > res.tar.zst; exit 0; }
R=${KROOT:-$KITS/gcs}; ZE=$R/ZENV_v1/zenv; W=$PWD; E=$W/lean; S=$E/src; O=$W/o; PY=$PY3; t0=$(date +%s)
export PYTHONDONTWRITEBYTECODE=1 PYTHONINTMAXSTRDIGITS=0 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PERP=${PERP:-2} UTR=$ZE/tubes
mkdir -p $E/out $S/FWSG/UZ $E/b $O;  CH=$($PY -B -c "import pickle,gzip,sys; d=pickle.load(gzip.open(sys.argv[1])); print('C%s_%s' % (d['unk'], '_'.join(''.join(str(int(v)) for v in r) for r in d['EX'])))" $CF); CHS=NEWCHART
for D in $ZE/lean $R/ZCHQ_*; do s=$D/src/FWSG; o=$D/out/FWSG; [ -d $s ] || { s=$D/FWSG; o=$s; }; for f in $s/$CH.done $s/$CH.lean $s/${CH}J.lean $s/${CH}J_ok.lean $s/${CH}K.lean $s/${CH}Q*.done $s/${CH}Q*.lean; do [ -s $f ] && ln -sfn $f $S/FWSG/ && CHS=store; done; for f in $o/$CH.olean $o/${CH}J.olean $o/${CH}J_ok.olean $o/${CH}K.olean $o/${CH}Q*.olean; do [ -s $f ] && ln -sfn $f $E/out/FWSG/; done; done; FR=$ZE/lean/out:$ZE/zpkit1:$ZE/front_grp_v1
GEN=fwb1_cellK_v1.py; case $CH in CZ*) [ -s $ZE/zpin/fwb1_cellK_turn_v1.py ] && true && GEN=fwb1_cellK_turn_v1.py;; esac
CONV=0; [ "${FZ:-1}" = 1 ] && [ -s $ZE/zpin/fz_conv_v3.py ] && true && CONV=1; F1=0; [ $CONV = 1 ] && grep -q FZFAST $ZE/zpin/fwb1_pair_v3.py && F1=${FZFAST:-1}
gen() { env ${HALF:+HALF=$HALF} FZFAST=$1 $PY -B $ZE/zpin/$GEN $ID $S $O $PAR $CF > $O/make.log 2>&1; rc=$?; [ $rc = 0 ] && [ $CONV = 1 ] || return 0; cp $O/build_cell.txt $O/build_cell_old.txt; $PY -B $ZE/zpin/fz_conv_v3.py $S $PAR $O/build_cell.txt > $O/conv.log 2>&1; cr=$?; }
back() { for f in $E/unmerged_fz/*.lean; do [ -s "$f" ] || continue; m=$(basename $f .lean); mv $f $S/${m//.//}.lean; done; cp $O/build_cell_old.txt $O/build_cell.txt; }   # old modules and list back
cr=0; gen $F1; if [ $rc = 0 ] && [ $CONV = 1 ] && [ $F1 = 1 ] && { [ $cr != 0 ] || grep -q '^FWSG\.H[opq][^	]*	[^	]*	OLD' $O/conv.log; }; then cp $O/conv.log $O/conv_fast.log; back; gen 0; fi; [ $cr = 0 ] || { back; echo "CONVERTER FAILED, old form" >> $O/conv.log; }
[ $rc = 0 ] && :
[ "${rc:-${urc:-0}}" = 0 ] && [ "${crc:-0}" = 0 ] && [ -z "${stop:-}" ] || { echo "no texts, code ${rc:-} ${urc:-} ${crc:-} ${stop:-}"; tail -n 3 $O/make.log $O/conv.log $O/union.log $O/cover.log 2> /dev/null | cut -c1-300; exit 5; }
exit 0
