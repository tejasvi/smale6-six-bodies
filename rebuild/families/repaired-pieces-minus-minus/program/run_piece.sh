#!/bin/bash
# run_piece.sh ROOT WORK NAME MODULE W0 W1 Q0 Q1 T0 T1 SLOT ROUTE STARTS RADII FORM
# one piece of the covering: the start roots at the centre of the box, the records of the five classes of roots, the Lean texts, and their last form
set -u
R=$1 W=$2 NAME=$3 MOD=$4 W0=$5 W1=$6 Q0=$7 Q1=$8 T0=$9; shift 9; T1=$1 SLOT=$2 ROUTE=$3 STARTS=$4 RADII=$5 FORM=$6
P=$R/program D=$R/data; PY=${PYTHON:-python3}; RUN="$PY -I -B $P/p11/kt4run_v1.py"; MP=${MOD//./\/}
fail() { echo "FAILED $NAME: $1" >&2; exit 1; }
GEN=$D/gen_NR_MM_K.json TREE=$D/INV23LX_PNa_v1.json BLOW=$D/BLOW_PNa_v3.json RP=$D/red_PNeP.json RF=$D/red_PNf.json
QB=npamc_emit_qb_v3.py; [ "$ROUTE" = p ] && { ROUTE=q QB=npamc_emit_qb_v2.py BLOW=$D/BLOW_PNa_v2.json; }; [ "$ROUTE" = r ] && { ROUTE=q QB=npamc_emit_qb_v7.py; }; [ "$ROUTE" = s ] && { ROUTE=q QB=npamc_emit_qb_v7.py; LIGHT=npamc_light_v3.py; export NPAMC_QB5=1; }        # route p: the first edition of route q, with eight tests in place of nine; routes r and s: its later editions
BOX="$W0 $W1 $Q0 $Q1 $T0 $T1"; KEYS="PNa PNb PNeP PNeM PNf"
C=$($PY -I -B -c "from fractions import Fraction as F; import sys; a=[F(x) for x in sys.argv[1:]]; print(*[(a[2*i]+a[2*i+1])/2 for i in range(3)])" $BOX) || fail centre
for S in ${STARTS//,/ }; do
  [ -s $W/seeds.json ] && break
  if [ "$S" = WALL ]; then
    [ "$ROUTE" = q ] && continue
    $RUN $P/p07/npamh_seeds_wall_v2.py $GEN $RP $RF $D/conv_${SLOT}_M.json $C $W/try.json > $W/log_seeds_$S.txt 2>&1 && mv $W/try.json $W/seeds.json
  elif [ "$ROUTE" = q ]; then $RUN $P/p07/$QB seedsqb $GEN $D/conv_${SLOT}_${S:0:1}.json $BLOW $C $W/try.json ${S:1} > $W/log_seeds_$S.txt 2>&1 && mv $W/try.json $W/seeds.json
  else $RUN $P/p07/npamh_emit_v1.py seeds $GEN $D/conv_${SLOT}_${S:0:1}.json $C $W/try.json ${S:1} > $W/log_seeds_$S.txt 2>&1 && mv $W/try.json $W/seeds.json; fi
  [ -e $W/try.json ] && mv $W/try.json $W/refused_$S.json
done
[ -s $W/seeds.json ] || fail "no start roots"
for k in $KEYS; do
  case $ROUTE in
    a) $RUN $P/p07/npamh_emit_v1.py --cross --canon --rect2 recs $GEN $TREE $W/seeds.json $BOX $k $W/recs_$k.jsonl;;
    q) $RUN $P/p07/$QB --qb --cross --canon --rect2 recs $GEN $BLOW $W/seeds.json $BOX $k $W/recs_$k.jsonl;;
  esac > $W/log_$k.txt 2>&1 &
  [ -z "${ONE_BY_ONE:-}" ] || wait
done; wait
for k in $KEYS; do grep -q "^DONE $k good \([0-9]*\) / \1" $W/log_$k.txt || fail "records of class $k: $(tail -n 1 $W/log_$k.txt | cut -c1-120)"; done
RECS="$W/recs_PNa.jsonl $W/recs_PNb.jsonl $W/recs_PNeP.jsonl $W/recs_PNeM.jsonl $W/recs_PNf.jsonl"; mkdir -p $W/lean; ok=0
for r in ${RADII//,/ }; do
  case $ROUTE in
    a) $RUN $P/p07/npamh_emit_v5c.py --cross --canon --rect2 --u4 --crossL --ysign --cubic --twin-dir=$P/p05 --twin-ext=$P/p03 emit $GEN $TREE $BOX $W/lean $MOD $r 20 $RECS;;
    q) $RUN $P/p07/$QB --qb --cross --canon --rect2 --u4 --crossL --ysign --cubic --twin-dir=$P/p05 --twin-ext=$P/p03 emit $GEN $BLOW $BOX $W/lean $MOD $r 20 $RECS;;
  esac > $W/log_emit.txt 2>&1 && { ok=1; break; }
done
[ $ok = 1 ] || fail "writing: $(tail -n 1 $W/log_emit.txt | cut -c1-160)"
light() { FAM=$(awk '/^abbrev kfR := / {print $4; exit}' $W/lean/$MP/B0.lean); mkdir -p $W/light $W/joined$1; $PY -I -B $P/p07/${LIGHT:-npamc_light_v2.py} $W/lean $MP $W/light $NAME B > $W/log_light.txt 2>&1 && $PY -I -B $P/p06/hjoin_v$1.py $W/lean/$MP $MOD $W/light/NPAMC1L NPAMC1L.$NAME $FAM $MOD $W/joined$1 copy > $W/log_join$1.txt 2>&1; }
old() { mkdir -p $W/$1 && cp -r $W/lean/. $W/$1/; [ $1 = H3 ] || $PY -I -B $P/p07/kt4f_fastify_v1.py $W/$1/$MP/B*.lean > $W/log_$1.txt 2>&1; [ $1 = H1 ] || $PY -I -B $P/p07/kt4f_rowref_v1.py $W/$1/$MP/B*.lean >> $W/log_$1.txt 2>&1; }
case $FORM in
  L3|L6) light ${FORM#L} || fail "light form";;
  H0) ;;
  H1|H2) old $FORM;;
  H[0123][0123][0123][0123][0123][0123]) mkdir -p $W/$FORM && cp -r $W/lean/. $W/$FORM/        # six digits: the form of each of the files B0 to B5 (a piece whose files were written in two forms)
    for d in 1 2 3; do case $FORM in H*$d*) old H$d;; esac; done
    for i in 0 1 2 3 4 5; do d=${FORM:$((i+1)):1}; [ $d = 0 ] || cp $W/H$d/$MP/B$i.lean $W/$FORM/$MP/B$i.lean || fail "form of B$i"; done;;
  ALL) light 3; light 6; old H1; old H2;;
esac
echo "done $NAME"
