#!/bin/bash
# make.sh MODULE OUT: writes the Lean texts of the piece to which MODULE belongs (some 8 or 16 files) below OUT.
# Needs python 3 with its standard library and a C compiler; a piece takes about a minute. PYTHON names another python, CC another compiler.
set -eu
F=$(cd "$(dirname "$0")" && pwd); M=$1; mkdir -p "$2"; OUT=$(cd "$2" && pwd)
export PYTHON=${PYTHON:-python3} LC_ALL=C
LINE=$(awk -F'\t' -v m="$M" 'BEGIN {if (m ~ /^NPAMC1L\./) {k = 2; sub(/^NPAMC1L\./, "", m); sub(/(K|R[0-9]+)$/, "", m)} else {k = 1; sub(/\.[^.]*$/, "", m)}} $k == m {print; exit}' "$F/data/pieces.tsv")
[ -n "$LINE" ] || { echo "no piece for $M in data/pieces.tsv" >&2; exit 1; }
IFS=$'\t' read -r PIECE NAME W0 W1 Q0 Q1 T0 T1 SLOT ROUTE STARTS RADII SET FORM <<< "$LINE"
W=$(mktemp -d "${TMPDIR:-/tmp}/cells.XXXXXX"); [ -n "${KEEP:-}" ] || trap 'rm -rf "$W"' EXIT; mkdir -p "$W/root" "$W/work"; cp -r "$F/program" "$W/root/"; mkdir "$W/root/data"; cp "$F"/data/*.json "$F"/data/pieces.tsv "$F"/data/fit.txt "$F"/data/powers.txt "$W/root/data/"
"$PYTHON" -I -B -c '
import os, sys
r = sys.argv[1]
for d, _, fs in os.walk(r):
    for f in fs:
        p = d + "/" + f
        if p.endswith((".py", ".json")):
            t = open(p).read()
            if "@ROOT@" in t: open(p, "w").write(t.replace("@ROOT@", r))' "$W/root"
H=$W/root/program/p11 X=$W/root/program/p04
# the arithmetic with double-precision numbers (fixed.c, every step in a fixed order) and two helpers with whole numbers; HELPERS names a folder that holds the three files *.so already
if [ -n "${HELPERS:-}" ]; then cp "$HELPERS"/cb_tm2k_v1.so "$HELPERS"/tm4k_v2.so "$H/"; cp "$HELPERS"/fixed_c.so "$X/"
elif command -v "${CC:-cc}" > /dev/null; then
  for c in cb_tm2k_v1 tm4k_v2; do "${CC:-cc}" -O2 -shared -fPIC -o "$H/$c.so" "$H/$c.c"; done
  "${CC:-cc}" -O3 -march=native -ffp-contract=off -shared -fPIC -o "$X/fixed_c.so" "$X/fixed.c" -lm 2> /dev/null || "${CC:-cc}" -O3 -ffp-contract=off -shared -fPIC -o "$X/fixed_c.so" "$X/fixed.c" -lm
else echo "make.sh needs a C compiler (cc, or the one named in CC)" >&2; exit 1; fi
"$PYTHON" -I -B "$X/fixed.py" || exit 3                                # do the digits come out as they should?  It says STOP if not
# the last digits of the records come from one of two orders of the sums, that of a matrix library with AVX-512 or with AVX2; every piece names its own
case $SET in a) export ORDER_OF_SUMS=0;; h) export ORDER_OF_SUMS=1;; esac
bash "$W/root/program/run_piece.sh" "$W/root" "$W/work" "$NAME" "$PIECE" $W0 $W1 $Q0 $Q1 $T0 $T1 $SLOT $ROUTE "$STARTS" "$RADII" "$FORM"
# the finished files go into OUT by renaming, so that calls side by side never see half a file
P=$(mktemp -d "$OUT/.cells.XXXXXX"); [ -n "${KEEP:-}" ] || trap 'rm -rf "$W" "$P"' EXIT
case $FORM in L3) cp -r "$W/work/joined3/." "$W/work/light/." "$P/";; L6) cp -r "$W/work/joined6/." "$W/work/light/." "$P/";; H0) cp -r "$W/work/lean/NPAMC1" "$P/";; H*) cp -r "$W/work/$FORM/NPAMC1" "$P/";; esac
( cd "$P" && find . -type f -name '*.lean' ) | while IFS= read -r f; do mkdir -p "$OUT/${f%/*}"; mv -f "$P/$f" "$OUT/$f"; done
[ -s "$OUT/$(echo "$M" | tr . /).lean" ] || { echo "$M was not written" >&2; exit 1; }
