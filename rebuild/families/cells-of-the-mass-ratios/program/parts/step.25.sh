set -u; ID=$1; CF=$2; HALF=$3; PAR=${4:-1}; TREE=${5:--}; [ "$HALF" = - ] && HALF=
R=${KROOT:-$KITS/gcs}; ZE=$R/ZENV_v1/zenv; W=$PWD; E=$W/lean; S=$E/src; O=$W/o; PY=$PY3; t0=$(date +%s)
export PYTHONDONTWRITEBYTECODE=1 PYTHONINTMAXSTRDIGITS=0 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PERP=${PERP:-2} UTR=$ZE/tubes
mkdir -p $E/out $S/FWSG/UZ $E/b $O;  CH=$($PY -B -c "import pickle,gzip,sys; d=pickle.load(gzip.open(sys.argv[1])); print('C%s_%s' % (d['unk'], '_'.join(''.join(str(int(v)) for v in r) for r in d['EX'])))" $CF); CHS=NEWCHART
for D in $ZE/lean $R/ZCHQ_*; do s=$D/src/FWSG; o=$D/out/FWSG; [ -d $s ] || { s=$D/FWSG; o=$s; }; for f in $s/$CH.done $s/$CH.lean $s/${CH}J.lean $s/${CH}J_ok.lean $s/${CH}K.lean $s/${CH}Q*.done $s/${CH}Q*.lean; do [ -s $f ] && ln -sfn $f $S/FWSG/ && CHS=store; done; for f in $o/$CH.olean $o/${CH}J.olean $o/${CH}J_ok.olean $o/${CH}K.olean $o/${CH}Q*.olean; do [ -s $f ] && ln -sfn $f $E/out/FWSG/; done; done; FR=$ZE/lean/out:$ZE/zpkit1:$ZE/front_grp_v1
env ${HALF:+HALF=$HALF} $PY -B $ZE/zpin/fwb1_cellK_v1.py $ID $S $O $PAR $CF > $O/make.log 2>&1; rc=$?
[ $rc = 0 ] && :
[ "${rc:-${urc:-0}}" = 0 ] && [ "${crc:-0}" = 0 ] && [ -z "${stop:-}" ] || { echo "no texts, code ${rc:-} ${urc:-} ${crc:-} ${stop:-}"; tail -n 3 $O/make.log $O/conv.log $O/union.log $O/cover.log 2> /dev/null | cut -c1-300; exit 5; }
exit 0
