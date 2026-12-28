#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE below OUT, and with it the other texts of the same box (17 of them, 20 where a coordinate can vanish or where two signs are needed).
# Needs bash, zstd, a C compiler, Python 3 with numpy. 5 to 60 seconds, one processor. It reads only this folder; its work files lie in OUT/_work.* and go at the end. Any number of calls may run side by side into one OUT: a finished text comes into its place in one step.
set -u; M=${1:?MODULE}; O=${2:?OUT}; H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); P=$H/program; PY="${PYTHON:-python3} -B"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 N3B_NOI=1
mkdir -p "$O/N3BW"; O=$(cd "$O" && pwd); W=$(mktemp -d "$O/_work.XXXXXX") || exit 1; trap 'rm -r "$W"' EXIT
B=$($PY "$P/box_of_module.py" "$M" "$H/data" "$W") || exit 1; read -r KEY TAG ARITH WAY <<< "$B"; D=$W/$KEY; L=$D/log.txt
# The certificate starts in floating point. The matrix library inside of numpy chooses kernel and block sizes by the processor, and with them the last digits.
# ARITH names the choice under which this box was made (README.md); SAME_BYTES=0 leaves the choice to the machine: other last digits, the same statements.
if [ "${SAME_BYTES:-1}" = 1 ]; then case $ARITH in 1) export OPENBLAS_CORETYPE=SkylakeX OPENBLAS_L2_SIZE=1024;; 2) export OPENBLAS_CORETYPE=SkylakeX OPENBLAS_L2_SIZE=2048;; 3) export OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=512;;
  4) export OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=512 NPY_DISABLE_CPU_FEATURES="X86_V4 AVX512_ICL AVX512_SPR";; esac; fi
[ -s "${PK2K_LIB:-}" ] || { export PK2K_LIB=$D/pk2k_v1.so; ${CC:-cc} -O2 -shared -fPIC -o "$PK2K_LIB" "$P/pk2k_v1.c" || exit 1; }   # or name a library that is compiled already
$PY "$P/q7b_wcert_v2.py" "$D/row.tsv" "$TAG" "$D" > "$L" 2>&1 || { echo "the certificate of $KEY was not found"; tail -n 2 "$L"; exit 2; }
run() { local a; a=$($PY "$P/$1" "${@:2}" 2>&1 | tail -n 1); echo "$1: $a" >> "$L"; case $a in *'ALL PASS'*) return 0;; esac; return 1; }          # one exact test; its last line says ALL PASS or FAIL
v=${WAY:2:1}; case $WAY in          # how both solutions of the box are excluded; one letter more where the multiplier follows the two solutions: its constants (README.md)
  C) N3B_NZF="$P/nz_w0U_v1.py" N3B_SUF=W run q7b_normnz_test_v5.py "$D";;                       # one constant for each expression
  K) run normw_rows_v1.py "$D" "$P/nz_w0U_v1.py" W 2;;                                          # one polynomial for each expression
  Kc) run normw_rows_v2.py "$D" "$P/nz_w0U_v1.py" W 2 || run normw_rows_v2.py "$D" "$P/nz_w0U_v1.py" W 3;;
  S) run signc_rows_v1.py "$D" "$P/nz_w0S_v1.py" W 2;;                                          # the sign of one quotient
  X) run normw_rows_v1.py "$D" "$P/nz_w0X_v1.py" W 2 && run centre_rows_v1.py "$D" 2 CW;;       # a coordinate can vanish
  Y) run normw_rows_v1.py "$D" "$P/nz_w0Y_v1.py" W 2 && run centre_rows_v1.py "$D" 3 CW;;
  F1) run follow_rows_v1.py "$D" "$P/nz_w0S_v1.py" W 4;;
  F?) run follow_rows_v2.py "$D" "$P/nz_w0S_v1.py" W 4 "${WAY:1:1}";;
  D?) run follow_rows_v2.py "$D" "$P/nz_w0D_v1.py" W 4 "${WAY:1:1}";;
  E*) export NZ_SG=1; [ "${WAY:1:1}" = m ] && NZ_SG=-1                                          # two signs; a fourth letter: other constants in the second test
    if [ -z "$v" ]; then run signc_rows_v1.py "$D" "$P/nz_w0M_v1.py" M 2 && run signc_rows_v1.py "$D" "$P/nz_w0E_v1.py" W 2; else run follow_rows_v2.py "$D" "$P/nz_w0M_v1.py" M 4 "$v" && run follow_rows_v2.py "$D" "$P/nz_w0E_v1.py" W 4 "${WAY: -1}"; fi;;
  *) echo "no way for $KEY: its texts are given as texts (texts.list)"; false;; esac || { echo "the exclusion test failed on $KEY"; tail -n 2 "$L"; exit 3; }
N3B_NZF="$P/nz_QuPW_v1.py" N3B_SUF=QW run q7b_normnz_test_v5.py "$D" || { echo "the second test failed on $KEY"; exit 3; }
R=$WAY; w=write_texts.sh; case $WAY in E*) R=${WAY:0:2}; w=write_texts_e.sh;; F?|D?) R=S; w=write_texts_e.sh;; Kc) R=K;; esac; fol=0; case $WAY in F?|D?|E??|E???) fol=1;; esac
[ $fol = 0 ] || { J=$($PY -c "import json, sys; sys.set_int_max_str_digits(0); print(json.load(open('$D/cert.json'))['J'])"); echo "{\"ok\": true, \"J\": $J, \"kr\": 1, \"ke\": 0, \"rw\": 0, \"W\": [], \"ws\": [0]}" | tee "$D/signcW.json" > "$D/signcM.json"; }     # place holders, the modules ..BM and ..BN are written again below
KD_ROUTE=$R PY="$PY" bash "$P/$w" "$D/wl" "$KEY" "$D" "$P/nz_w0U_v1.py" "$P/nz_QuPW_v1.py" >> "$L" 2>&1 && $PY "$P/q7b_wiq_v1.py" "$D/wl" "$KEY" "$D/cert.json" >> "$L" 2>&1 || { echo "writing the texts of $KEY failed"; tail -n 3 "$L"; exit 4; }
if [ $fol = 1 ]; then x=${WAY:1:1}; case $WAY in F1) $PY "$P/bm_follow_v1.py" "$D/wl" "$KEY" "$D";; F?) $PY "$P/bm_follow_v2.py" "$D/wl" "$KEY" "$D" W KDWS.NzS0 BM WNORM POS;; D?) $PY "$P/bm_follow_v2.py" "$D/wl" "$KEY" "$D" W FLS.NzD0 BM WNORM POS;;
  E*) $PY "$P/bm_follow_v2.py" "$D/wl" "$KEY" "$D" W K1J1E.NzE$x BM WNORM POS && $PY "$P/bm_follow_v2.py" "$D/wl" "$KEY" "$D" M K1J1E.NzM$x BN WNORMM POSM;; esac >> "$L" 2>&1 || { echo "writing the last texts of $KEY failed"; tail -n 3 "$L"; exit 4; }; fi
mv -f "$D"/wl/N3BW/*.lean "$O/N3BW/"; [ -s "$O/$(tr . / <<< "$M").lean" ] || { echo "$M is not among the texts of $KEY"; exit 5; }
