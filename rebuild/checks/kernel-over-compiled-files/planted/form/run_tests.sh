#!/bin/bash
# run_tests.sh [BULK] : the small planted files, through the full kernel and with LOGIC=1. Needs lean in PATH. Everything is written to a new folder tests/out. Last line: ALL n AS EXPECTED, or the ones that are not
set -u; export LC_ALL=C.UTF-8; T=$(cd "$(dirname "$0")" && pwd); X=${1:-$T/../out/bulk}; O=$T/out; mkdir "$O" || { echo "folder $O stands already"; exit 2; }; X=$(cd "$(dirname "$X")" && pwd)/$(basename "$X")
export LEAN_SYSROOT=${LEAN_SYSROOT:-$(lean --print-prefix)}; cd "$O"; mkdir t tc to cuts cutsc; echo Init > base.txt; n=0; bad=0
cp "$T/LB.lean" LB.lean; lean -o t/LB.olean LB.lean || exit 2; lean --run "$T/mk.lean" t || exit 2
cp "$T/LB_changed.lean" tc/LB.lean; (cd tc && lean -o LB.olean LB.lean) || exit 2; cp "$T/LB_othertype.lean" to/LB.lean; (cd to && lean -o LB.olean LB.lean) || exit 2; cp t/G1.olean t/G3.olean tc/; cp t/G1.olean t/G3.olean to/
is() { n=$((n + 1)); [ -n "$2" ] && [ -n "$3" ] || { bad=$((bad + 1)); printf 'NOT EXPECTED  %-34s an empty answer (wanted %s, came %s)\n' "$1" "$2" "$3"; return; }; case "$3" in "$2"*) printf 'as expected   %-34s %s\n' "$1" "${3:0:110}";; *) bad=$((bad + 1)); printf 'NOT EXPECTED  %-34s wanted %s, came %s\n' "$1" "$2" "${3:0:160}";; esac; }
word() { grep -v '^#' "$1" | awk -F'\t' -v m="$2" '$1 == m {print $7}'; }
for m in LB G1 G2 G3 G4 G5 G6 W1 W2 W3 X1 X2 X3 X4 X5 X6 X7 Y1 Y2 Y3 Y4 Y5 D1; do echo $m; done > l.txt; printf 'G1\nG3\n' > lc.txt
LEAN_PATH=$O/t "$X" base.txt l.txt 1 > full.tsv 2> full.err; LEAN_PATH=$O/t LOGIC=1 CUTS=$O/cuts "$X" base.txt l.txt 1 > logic.tsv 2> logic.err
LEAN_PATH=$O/tc "$X" base.txt lc.txt 1 > cfull.tsv 2> cfull.err; LEAN_PATH=$O/tc LOGIC=1 CUTS=$O/cutsc "$X" base.txt lc.txt 1 > clogic.tsv 2> clogic.err
LEAN_PATH=$O/to "$X" base.txt lc.txt 1 > ofull.tsv 2> ofull.err; LEAN_PATH=$O/to LOGIC=1 "$X" base.txt lc.txt 1 > ologic.tsv 2> ologic.err
echo "-- the full kernel: right files ok, every wrong one refused"
for m in LB G1 G2 G3 G4 G5 G6 Y4 D1; do is "full $m" ok "$(word full.tsv $m)"; done; for m in W1 W2 W3 X1 X2 X3 X4 X5 X6 X7 Y1 Y2 Y3 Y5; do is "full $m" REFUSED "$(word full.tsv $m)"; done
echo "-- LOGIC=1: wrong logic refused; a wrong computation passes and stands in the list (W1 W2 W3 Y3)"
is "logic LB" "LOGIC ok, left 2 computations" "$(word logic.tsv LB)"; for m in G1 G2 G3 G4 G5 G6 W1 W2 W3 Y3 Y4 D1; do is "logic $m" "LOGIC ok, left 1 computations" "$(word logic.tsv $m)"; done; for m in X1 X2 X3 X4 X5 X6 X7 Y1 Y2 Y5; do is "logic $m" REFUSED "$(word logic.tsv $m)"; done
echo "-- a leaf over a CHANGED CHECKER of the same type: the full kernel refuses it, LOGIC=1 passes it and leaves the equation, which is false now"
is "full G1, changed checker" REFUSED "$(word cfull.tsv G1)"; is "logic G1, changed checker" "LOGIC ok, left 1 computations" "$(word clogic.tsv G1)"
is "same sum as over the old checker" "$(word logic.tsv G1 | sed 's/.*sum //')" "$(word clogic.tsv G1 | sed 's/.*sum //')"
echo "-- a leaf over a checker of ANOTHER TYPE: refused in both ways where the statement names it (G3)"
is "full G3, checker of another type" REFUSED "$(word ofull.tsv G3)"; is "logic G3, checker of another type" REFUSED "$(word ologic.tsv G3)"
echo "-- the LIST of the equations: its sum made again by a second program; one statement exchanged gives another sum"
sum() { lean --run "$T/resum.lean" "$@" | sha256sum | cut -c1-16; }
for m in G1 W1 W3 LB; do is "sum of the list of $m again" "$(word logic.tsv $m | sed 's/.*sum //')" "$(sum cuts/$m.olean)"; done
a=$(sum cuts/G1.olean); b=$(word logic.tsv W1 | sed 's/.*sum //'); n=$((n + 1)); if [ -n "$a" ] && [ -n "$b" ] && [ "$a" != e3b0c44298fc1c14 ] && [ "$a" != "$b" ]; then echo "as expected   the list of W1 with the statement of G1 in its place: sum $a, the line says $b"; else bad=$((bad + 1)); echo "NOT EXPECTED  an exchanged statement has the same sum"; fi
echo "-- what is left, in words"; lean --run "$T/left.lean" cuts
[ $bad = 0 ] && echo "ALL $n AS EXPECTED" || echo "$bad OF $n NOT AS EXPECTED"
